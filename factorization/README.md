# kategoria::factorization

*Status: draft (2026-11-29; [decision 0006](../development/decisions/0006-factorization-sheaves-procedural-and-spaces.md)).* Exact finite-set and relational ($\mathbf{Rel}$) factorisation, kernel-pair recoverability, judgment sufficiency, contextual naturality, update commutation, relational soundness, and trajectory realisability.

## 1. Concepts

Given finite spaces of historical configurations $H$, available expressions $S$, selected characteristics $R$, and judgments $A$ with maps $e : H \to S$, $q : H \to R$, $j : H \to A$:

- **Feature recoverability ($q = d \circ e$)** and **judgment sufficiency ($j = \pi \circ q$)** are decided by checking the kernel-pair condition ($e(h_1)=e(h_2) \implies q(h_1)=q(h_2)$). Every constructed factor is independently verified before `Verdict::holds` is returned; every failure names the merged pair $(h_1, h_2)$ that separates after the target map.
- **Contextual naturality** checks componentwise factorisation of natural transformations $q : \mathsf{H} \Rightarrow \mathsf{R}$ and $j : \mathsf{H} \Rightarrow \mathsf{A}$ between set-valued functors on a finite category $\mathcal{C}$, verifying $\mathsf{A}(u) \circ \pi_c = \pi_{c'} \circ \mathsf{R}(u)$ at every arrow $u : c \to c'$.
- **Update commutation ($q \circ T = \overline{T} \circ q$)** checks whether a state update $T : H \to H$ descends deterministically to $R$, and checks multi-step composition $J \circ T_n \circ \dots \circ T_1 = \pi \circ \overline{T}_n \circ \dots \circ \overline{T}_1 \circ q$.
- **Relational soundness ($q \circ T \subseteq \overline{T} \circ q$) and trajectory realisability** represent non-deterministic abstract updates in $\mathbf{Rel}$, compute the minimal sound relation $\overline{T}_{\min}$, and decide whether every abstract trajectory up to a bound corresponds to an actual concrete trajectory in $(H, T)$—exhibiting the shortest spurious abstract trajectory when one exists.

## 2. Checks

`check_kategoria_factorization` tests every theorem against brute-force enumeration, the agreement-under-coercion recoverability failure, the three-state update counterexample ($0 \to 0 \to 1$ spurious trajectory), contextual naturality over finite categories, and multi-step update composition.
