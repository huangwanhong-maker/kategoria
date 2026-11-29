# kategoria::sheaves

*Status: draft (2026-11-29; [decision 0006](../development/decisions/0006-factorization-sheaves-procedural-and-spaces.md)).* Finite Grothendieck sites, presheaves, locality and gluing verification, explicit gluing obstructions, and exact abelian Čech $\check{H}^1$ cohomology obstruction certificates.

## 1. Concepts

A finite **site** $(\mathcal{C}, J)$ is a finite category $\mathcal{C}$ equipped with covering families $\{u_i : U_i \to U\}_{i \in I}$. A **presheaf** $P : \mathcal{C}^{\mathrm{op}} \to \mathbf{FinSet}$ assigns a finite set of local sections to each context $U$ and restriction maps $P(u) : P(U) \to P(V)$ along each morphism $u : V \to U$.

- **Overlap compatibility:** a family $\{s_i \in P(U_i)\}$ is compatible iff for every common refinement $W \xrightarrow{p_1} U_i$, $W \xrightarrow{p_2} U_j$ commuting over $U$ ($u_i \circ p_1 = u_j \circ p_2$), $P(p_1)(s_i) = P(p_2)(s_j)$.
- **Locality (separation) and gluing (descent):** $P$ is a sheaf on $(\mathcal{C}, J)$ iff every compatible family over every cover glues to a **unique** global section $s \in P(U)$. Failures distinguish:
  1. `overlap_mismatch` — local readings already contradict on a shared overlap $W$;
  2. `gluing_obstruction` — local readings agree on every overlap, yet zero global sections exist;
  3. `ambiguous_gluing` — locality fails: two or more distinct global sections restrict identically on the cover.
- **Abelian Čech $\check{H}^1$ obstructions:** for a finite cover nerve $\mathcal{U}$ and an integer ($\mathbb{Z}$) or modular ($\mathbb{Z}/m$) 1-cocycle $c_{ij}$ on overlaps, checks the triple-overlap cocycle condition and decides $[c] = 0 \in \check{H}^1(\mathcal{U}, A)$ exactly by spanning-tree potential integration, returning either a verified trivialising 0-cochain $g$ ($g_j - g_i \equiv c_{ij}$) or a certified non-zero holonomy cycle witnessing $[c] \neq 0$.

## 2. Checks

`check_kategoria_sheaves` tests constant and locally constant sheaves on finite open-set posets, locality failures, overlap mismatches, compatible-yet-ungluable presheaves, and Čech $\check{H}^1$ trivial and obstructed cocycles over $\mathbb{Z}$ and $\mathbb{Z}/2$.
