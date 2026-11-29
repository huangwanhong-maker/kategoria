# kategoria::lean

*Status: draft (2026-11-29; [decision 0006](../development/decisions/0006-factorization-sheaves-procedural-and-spaces.md)).* Pure C++20 Lean 4 emitter for `kategoria` finite factorization/update squares and Čech $\check{H}^1$ cochains targeting `formal/lean/Noetarium/Category/`.

## 1. Concepts

`kategoria` remains strictly pure (zero I/O, zero subprocesses). This module emits self-contained Lean 4 source files representing concrete finite maps, factorization squares, update squares, and Čech cocycles together with `#print axioms` audit commands, so finite C++ witnesses and counterexamples can be independently double-checked by Lean 4's trusted kernel.

## 2. Checks

`check_kategoria_lean` verifies Lean 4 emission for factorization maps, commuting update squares, failing update counterexamples, and Čech cocycle obligations.
