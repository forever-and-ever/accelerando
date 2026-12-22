"""Propose a placement. Only kernel replay can certify a proposal."""

import json
import sys
from collections import defaultdict
from dataclasses import dataclass
from typing import TypedDict

import z3


class Edge(TypedDict):
    source: int
    finish: bool
    lag: int
    back: int


class Draw(TypedDict):
    unit: str
    tick: int
    amount: int


class Route(TypedDict):
    duration: int
    uses: list[Draw]


class Job(TypedDict):
    release: int
    routes: list[Route]
    needs: list[Edge]


class Graph(TypedDict):
    jobs: list[Job]
    supply: dict[str, int]


class Request(TypedDict):
    graph: Graph
    horizon: int
    calls: int
    period: int | None


@dataclass(frozen=True, slots=True)
class Candidate:
    tick: int
    via: int
    finish: int
    chosen: z3.BoolRef


type Placement = list[tuple[int, int]]


def propose(request: Request) -> list[Placement] | None:
    graph = request["graph"]
    jobs = graph["jobs"]
    period = request["period"]
    calls = request["calls"]
    limit = request["horizon"]
    if calls < 1 or limit < 1 or (period is not None and period < 1):
        raise ValueError("need positive calls, horizon and period")
    if any(e["back"] for j in jobs for e in j["needs"]):
        raise ValueError("independent calls cannot have recurrence edges")
    solver = z3.SolverFor("QF_FD")
    solver.set(timeout=30000)
    usage: dict[tuple[str, int], list[tuple[z3.BoolRef, int]]] = defaultdict(list)
    batch: list[list[list[Candidate]]] = []
    for copy in range(calls):
        choices: list[list[Candidate]] = []
        for i, job in enumerate(jobs):
            options = []
            for via, route in enumerate(job["routes"]):
                length = route["duration"]
                for t in range(job["release"], limit - length + 1):
                    chosen = z3.Bool(f"s{copy}_{i}_{t}_{via}")
                    options.append(Candidate(t, via, t + length, chosen))
                    for draw in route["uses"]:
                        tick = t + draw["tick"]
                        if period is not None:
                            tick %= period
                        usage[draw["unit"], tick].append((chosen, draw["amount"]))
            if not options:
                return None
            solver.add(z3.PbEq([(o.chosen, 1) for o in options], 1))
            choices.append(options)
        for job, options in zip(jobs, choices, strict=True):
            for edge in job["needs"]:
                for option in options:
                    support = [
                        p.chosen
                        for p in choices[edge["source"]]
                        if (p.finish if edge["finish"] else p.tick) + edge["lag"]
                        <= option.tick
                    ]
                    solver.add(z3.Implies(option.chosen, z3.Or(support)))
        batch.append(choices)
    for (unit, _), terms in usage.items():
        solver.add(z3.PbLe(terms, graph["supply"][unit]))
    status = solver.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise RuntimeError(solver.reason_unknown())
    model = solver.model()
    return [
        [
            (o.tick, o.via)
            for options in choices
            for o in options
            if z3.is_true(model.eval(o.chosen))
        ]
        for choices in batch
    ]


if __name__ == "__main__":
    print(json.dumps(propose(json.load(sys.stdin))))
