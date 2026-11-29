# kategoria::procedural

*Status: draft (2026-11-29; [decision 0006](../development/decisions/0006-factorization-sheaves-procedural-and-spaces.md)).* Typed procedural path categories, deterministic ($\mathbf{FinSet}$) and relational ($\mathbf{Rel}$) transition semantics functors, commutativity and noncommutativity verification, and strict 2-categorical 2-cells with interchange law verification.

## 1. Concepts

Procedural histories are generated freely by a typed event quiver $(V, E, \mathrm{src}, \mathrm{tgt})$:

- **Objects** are procedural configurations (state types); **generating morphisms** are events; **morphisms** are finite composable paths preserving distinct histories even when they share endpoints.
- **Transition semantics functors** $I : \mathcal{P} \to \mathbf{FinSet}$ or $I : \mathcal{P} \to \mathbf{Rel}$ evaluate every composite history strictly by composition $I(e_n \circ \dots \circ e_1) = I(e_n) \circ \dots \circ I(e_1)$.
- **Noncommutativity verification** decides $I(p_1) = I(p_2)$ vs. $I(p_1) \neq I(p_2)$ on parallel procedural paths, returning the exact witness state $x$ where different event orders yield different outcomes.
- **2-Cells and interchange** model reasoned transformations between parallel histories (or natural transformations between rival semantic functors) with vertical ($\bullet$) and horizontal ($\ast$) composition, verifying the 2-categorical interchange law $(\beta' \bullet \beta) \ast (\alpha' \bullet \alpha) = (\beta' \ast \alpha') \bullet (\beta \ast \alpha)$.

## 2. Checks

`check_kategoria_procedural` verifies path composition, noncommutativity on the deduct-and-cap example ($C(D(100)) = 80 \neq 70 = D(C(100))$), relational path semantics, and strict 2-category interchange verification (including planted interchange violations).
