# 0006. Factorization, Sheaves, Procedural Path Categories, Semantic Space Contracts, and Lean Export

- **Status:** Accepted, provisionally (2026-11-29).
- **Date:** 2026-11-29
- **Decided by:** Antigravity, under the infrastructure's [ADR 0185](../../../../development/decisions/0185-lean-categorical-verification-and-hermeneia.md).

## 1. Context

`kategoria` previously verified finite categories, functors, natural transformations, limits, set-valued functors, presentations, monoidal theories, resources, and ontologies. To support algebraically sound verification of interpretation, lossy compression, local-to-global coherence, order-dependent procedures, and space-agnostic semantic reasoning without assuming a metric, five additional general categorical capabilities are required:

1. Exact factorisation through quotients / kernel pairs, relational semantics ($\mathbf{Rel}$), update commutation, and trajectory realisability;
2. Finite Grothendieck sites, sheaves, gluing obstruction witnesses, and exact abelian Čech $\check{H}^1$ cohomology obstructions;
3. Typed procedural path categories, deterministic and relational transition semantics, noncommutativity witnesses, and strict 2-categories with interchange law checking;
4. Algebraic contracts for Semantic Space Categories (explicitly admitting non-metric spaces such as order-enriched and sheaf-equipped spaces alongside opt-in metric/Lipschitz spaces) and cross-space alignment verification;
5. Pure Lean 4 export so finite C++ witnesses and counterexamples can be independently double-checked by Lean 4's kernel.

## 2. Decision

Add five header-only modules after `ontologies`, keeping all existing invariants (pure C++20, zero I/O, exact `Verdict` with evidence/counterexamples, search and check apart, dependencies restricted to `morphe` and `calx`):

- `factorization` (on `sets`);
- `sheaves` (on `sets`);
- `procedural` (on `factorization`);
- `spaces` (on `functors`, `sheaves`);
- `lean` (on `factorization`, `sheaves`).

## 3. Consequences

`kategoria` grows from 268 checks across 10 modules to 15 modules covering finite factorisation, sheaves/Čech $\check{H}^1$, procedural 2-categories, non-metric & metric semantic spaces, and pure Lean 4 obligation emission, while remaining completely pure and backward-compatible.
