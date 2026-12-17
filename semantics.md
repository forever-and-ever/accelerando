# Page reconstruction

Recover a missing page of a five-member RAID-5 stripe. Four 4,096-byte
pages A, B, C and D survive. For every byte index i in [0,4096), write

    O[i] = A[i] xor B[i] xor C[i] xor D[i].

This covers rebuilding parity and any one data page. Contents are arbitrary,
including the initial output. No invariant relates the four surviving pages.

## Boundary

The machine is a single x86-64 user thread on Zen 2, AVX2 enabled. RDI points
to O; RSI, RDX, RCX and R8 point to A through D. The five page-aligned regions
are pairwise disjoint ordinary WB memory. All addresses through one past
each page are canonical without wrap. Only these pages are data operands;
only O is writable. No other entry state carries information about their
contents. Code is immutable and disjoint. A replacement must terminate by
falling through the region without a fault. It may clobber RAX, RDI, R9,
arithmetic flags and YMM0–3. Preserve all other caller state. Use no
external agents, observations of timing or nonarchitectural channels.

The entry and exit are labels inside an AVX region. Function call, return,
transition cleanup and feature dispatch belong to its caller. A new
independent stripe is presented on each invocation. Code and pages are hot,
TLB hits, one thread, perfect control prediction. Measure dynamic work for
the entire page, in core cycles, including setup and loop control.

## Clock: Flint 1

This is an analytical throughput estimate for hot integer kernels. Its
inputs are dynamic architectural instructions in execution order. A fault
or divergence is infeasible. Use the worst legal input. No implementation
may reuse input observations across invocations.

Count read and write transfers R and W separately. Each memory operand
touches one transfer per naturally aligned 32-byte sector accessed, counted
again at the next access. Count both directions of a read-modify-write.
Expand repeated and scattered accesses, including implicit reads. Each
transfer carries at most 32 bytes. Indexed stores I (base plus an index
register) also occupy a general address pipe; base plus displacement alone
does not. L1 access through any instruction is charged. Cache residence
does not make a byte available to computation without a read.

One dispatch slot per instruction; count a repeated operation once per
iteration. Charge encoded bytes B once per dynamic instruction. Each
control transfer uses a branch slot. Each nonbranch with a vector, x87
or MMX data register uses a vector slot, except plain data transfers;
other nonbranches use an integer slot. Count the whole instruction once
even when several operands participate. The pressure term in cycles is
the ceiling of the maximum of:

    (R+I)/2, W, (R+W)/3, dispatch/6, B/32, integer/4, vector/4, branches.

The second term is a dataflow span. Rename register writes. Track true
dependencies on registers (including flags) and memory bytes. Disjoint
stores do not serialize. Instruction j, numbered from zero, is released
no earlier than floor(j/6) or the completion of all instructions through
j−192, whichever is later. An address waits for its operands and release.
A load waits for the address and last writers, then takes five cycles.
Execution waits for release, data operands and loads. A memory-to-register
move adds no execution latency. Other operations take one cycle, including
a store after both address and data are ready. Charge the maximum completion
time over the page. The price is the larger of pressure and span.

These rules deliberately idealize long-latency and microcoded operations
outside the prediction envelope. They still receive a price. Their actual
speed is not an accuracy claim. Optimum means no correct replacement costs
less, not uniqueness, instruction minimality or minimum physical time.

## Challenger coverage

Fix all non-input state. Flatten A through D to offsets 0 through 16,383.
An execution can be replayed on any input that agrees at the offsets it
observed. Its observations fit in its read transfers. This follows by
following the same successive architectural transitions: when the state
and all values read agree, the next state and address choices agree. Reads
of earlier writes carry no fresh input. The bound may grant an adversary
arbitrary computation, extra private memory and arbitrary adaptive byte
probes subject only to those two constraints. The instruction decoder for
the witness is not a legality filter for challengers.

## Validation

Target maximum multiplicative error 1.2 on held-out implementations of
this page operation on the Ryzen 9 3900XT. For prediction p and median
observed cycles m, use max(p/m,m/p); take the maximum across variants.
The timed loop includes the common call wrapper. Retain that overhead.
The envelope is ordinary aligned temporal integer loads, XORs, stores
and loop control. Calibration: GCC 16 vectorization, power-of-two unroll
factors, addressing modes, and pure AVX2 traffic. Hold out odd unroll
factors, explicit register-only XOR trees and scalar implementations.
