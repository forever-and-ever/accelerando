"""Publish the obligations and justifications from the normative contract."""

from dataclasses import asdict, dataclass
from pathlib import Path


@dataclass(frozen=True, slots=True)
class Rule:
    rule: str
    obligation: str
    reason: str


def clauses(source: str, title: str, required: tuple[str, ...]) -> list[dict[str, str]]:
    heading = f"\n### {title}\n\n"
    if source.count(heading) != 1:
        raise ValueError(f"expected one {title} contract")
    table = source.split(heading)[1].split("\n\n", 1)[0].splitlines()
    if table[:2] != ["| Rule | Obligation | Reason |", "|---|---|---|"]:
        raise ValueError(f"{title}: missing contract columns")
    rules = []
    for line in table[2:]:
        match [field.strip() for field in line.split("|")]:
            case ["", rule, obligation, reason, ""] if rule and obligation and reason:
                rules.append(Rule(rule, obligation, reason))
            case _:
                raise ValueError(f"{title}: incomplete rule: {line}")
    if tuple(row.rule for row in rules) != required:
        raise ValueError(f"{title}: expected {', '.join(required)}")
    return [asdict(row) for row in rules]


def rules(title: str, abi: str) -> dict[str, list[dict[str, str]]]:
    source = (Path(__file__).resolve().parents[1] / "semantics.md").read_text()
    result = {
        "function": clauses(
            source,
            title,
            ("Entry" if title == "Pattern function" else "Inputs", "Result", "Charge"),
        ),
        "common": clauses(
            source,
            "Common rules",
            ("Freedom", "Effects", "Stack", "Isolation", "Boundary", "Assumption"),
        ),
        "platform": clauses(source, abi, ("Platform", "Return")),
        "interface": clauses(
            source,
            f"{title} on {abi}",
            ("Arguments", "Placement", "Projection")
            if title == "Wide bitmap function"
            else ("Arguments", "Projection", "Stores")
            if title == "Pattern function"
            else ("Arguments", "Projection"),
        ),
    }
    if title == "JSON prefix function":
        result["inline"] = clauses(
            source,
            "JSON prefix inline region on x86-64",
            ("Inputs", "Result", "Charge"),
        )
    return result
