# kategoria::spaces

*Status: draft (2026-11-29; [decision 0006](../development/decisions/0006-factorization-sheaves-procedural-and-spaces.md)).* Algebraic contracts for Semantic Space Categories—explicitly supporting **non-metric** spaces (discrete, relational, poset/Heyting order-enriched, Grothendieck sites/sheaves) alongside opt-in metric/Lipschitz spaces—and functorial cross-space alignment verification.

## 1. Concepts

A **Semantic Space Category** (`SpaceCategory`) declares:

1. A base finite category $\mathcal{S}$ (always verified by `finite::validate`—no metric required).
2. Opt-in algebraic capabilities, each verified only when declared:
   - `order_enriched`: hom-set preorders/posets preserved by composition (e.g. Heyting lattices, authority preorders, refinement domains — non-metric);
   - `relational`: multi-valued relational semantics ($\mathbf{Rel}$ / allegory structure — non-metric);
   - `site_sheaf`: finite Grothendieck site for local-to-global gluing (non-metric);
   - `metric_lipschitz`: optional carrier distance matrix verified for metric axioms (non-negativity, identity of indiscernibles, symmetry, triangle inequality) plus $L$-Lipschitz morphism verification.

**Alignment verification (`verify_alignment`)** compares two semantic space categories $(\mathcal{S}_1, \mathcal{S}_2)$ along a candidate map $F : \mathcal{S}_1 \to \mathcal{S}_2$, certifying functoriality and each requested preservation invariant (faithfulness/distinction preservation, order monotonicity, or Lipschitz bound) and naming the exact witness where alignment fails.

## 2. Checks

`check_kategoria_spaces` tests non-metric discrete, order-enriched, and site-equipped semantic spaces, opt-in metric/Lipschitz spaces (including triangle-inequality and Lipschitz violations), and cross-space alignment preservation and breakage.
