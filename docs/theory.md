# Categories Computed With: What kategoria Decides, and on What It Rests

Status: **draft** (2026-11-12).

This note states what each module of kategoria computes, the definitions it uses, and why its answers are right. Definitions follow Mac Lane, *Categories for the Working Mathematician* (2nd ed., 1998; cited as CWM with chapter and section). Statements proved here are short; the others are cited.

## 1. Categories Given Whole

**Definition 1.1.** A *finite category* $\mathcal C$ is finite sets of objects and arrows, maps $\operatorname{dom}, \operatorname{cod}$, an identity $1_a$ for each object, and a composite $g \circ f$ for each pair with $\operatorname{cod} f = \operatorname{dom} g$, such that $\operatorname{dom}(g \circ f) = \operatorname{dom} f$, $\operatorname{cod}(g\circ f) = \operatorname{cod} g$, $f \circ 1 = f = 1 \circ f$, and $h \circ (g \circ f) = (h \circ g)\circ f$ (CWM I.1).

It is held as its table of composition (`finite::Category`), of $n^2$ entries for $n$ arrows. `validate` examines every instance of every axiom, $O(n^3)$, and answers a failure with the arrows at which it fails. Every other claim about a finite category is a statement about finitely many arrows, and is decided by examining them.

*Remark.* Thin categories are preorders; categories with one object are monoids; groupoids with one object are groups. The families of `finite` are these, with the full subcategories of $\mathbf{FinSet}$ and of the simplex category $\Delta$ on their first objects.

**Proposition 1.2 (generators).** In a category where an arrow $d$ has a retraction $s$ ($s \circ d = 1$), $d = (d \circ s)\circ d$ is a composite of two arrows that are not identities. So "the arrows that are no composite of two non-identities" generate a partial order (they are its covers) and need not generate a category with retractions.

*Consequence.* `finite::generators` uses the basis a construction gives (the covers of a partial order; the faces and degeneracies of $\Delta$; a presentation's own generators; a product's pairs of a generator and an identity). Without one it adds arrows in order until they generate, and says that the choice is one that generates and not a canonical one. The faces and degeneracies of $\Delta_{\le 2}$ are themselves not the fewest that generate: $\delta_0 = \sigma_1 \delta_0 \delta_1$ (a check of `presentations`).

## 2. Evidence

**Definition 2.1.** A *verdict* on a claim is one of *holds*, *fails*, *undecided*, with a reason and named pieces of evidence (`kernel::Verdict`).

The rule of the library has three parts.

1. *Universal claims* ("$F$ keeps every composite", "every cone factors once") over a finite structure are decided by examining every instance. A failure is answered with a counterexample, by name.
2. *Existential claims* ("there is a limit", "there is a left adjoint", "the two paths are equal", "the categories are isomorphic") are decided by a search. What the search finds is a *witness*, and it is verified by a function that states the definition and does not share the search's code: `is_limit` for `limit`, `verify_adjunction` for `left_adjoint`, `check` for `prove`, `verify` for every functor found. A witness that does not verify is reported as undecided, never as holding.
3. *Negative existential claims* have no small witness in general. They are answered *fails* only where the search is exhaustive over a finite space (every cone was a candidate; every bijection was tried), and that is said; or where a certificate of another kind exists (two different normal forms under a rewriting system verified to be confluent, §5). Otherwise the answer is *undecided*.

*Remark.* This is the criterion of de Bruijn for proof checkers, in the small: the part that must be trusted is the part that checks, and it is kept short (`presentations::check` is thirty lines and knows only the equations).

## 3. Functors, Transformations, Adjoints

**Search for functors.** A functor $F : \mathcal C \to \mathcal D$ is determined by its values on arrows that generate $\mathcal C$. `for_each_functor` assigns arrows one at a time and carries each assignment to its consequences: the ends of an arrow fix the images of its objects; an identity goes to an identity; two assigned arrows that compose fix the image of their composite. It branches only where nothing forces a value.

**Proposition 3.1.** The assignments `for_each_functor` completes are exactly the functors $\mathcal C \to \mathcal D$, each once.

*Proof.* Every propagation step is forced by the definition of a functor, so no functor is lost, and the search tries every value of every arrow it branches on. A completed assignment has every arrow assigned and every composable pair propagated without conflict, so it keeps ends, identities and composites. Two completed assignments differ at some branch, so none is visited twice. $\square$

The checks compare the count with the naive enumeration of all maps of arrows, and with closed forms ($\binom{m+k-1}{m}$ monotone maps from the ordinal $m$ to the ordinal $k$; homomorphisms between small groups).

**Equivalence.** A functor is an equivalence exactly when it is full, faithful and essentially surjective (CWM IV.4, Theorem 1). `equivalence` builds the functor back by choosing, for each object $d$, an object $c_d$ with an isomorphism $F c_d \cong d$, and verifies what it built. Two finite categories are equivalent exactly when their skeletons are isomorphic (CWM IV.4), which `equivalent` decides by searching for a functor injective on arrows.

**Adjoints.** $R : \mathcal D \to \mathcal C$ has a left adjoint exactly when every object $c$ has a universal arrow $c \to R d$ (CWM IV.1, Theorem 2). `left_adjoint` searches for one at each object; where an object has none it is named, and the answer is *fails* (the search over $d$ and over arrows $c \to Rd$ is exhaustive). Where every object has one, the adjoint, its unit and its counit are built and `verify_adjunction` checks naturality and both triangle identities. A right adjoint is a left adjoint between the opposite categories.

**Monads.** `verify_monad` checks the unit and associativity laws (CWM VI.1); `monad_of` gives $T = RL$, $\eta$, $\mu = R\varepsilon L$; `eilenberg_moore` and `kleisli` build the categories of algebras and of free algebras (CWM VI.2, VI.5).

## 4. Limits

**Definition 4.1.** A *cone* on $D : \mathcal J \to \mathcal C$ is an object $a$ with arrows $\lambda_j : a \to D j$ such that $D u \circ \lambda_j = \lambda_k$ for each $u : j \to k$. It is a *limit* when every cone $(b, \kappa)$ has exactly one $h : b \to a$ with $\lambda_j \circ h = \kappa_j$ for all $j$ (CWM III.3–III.4).

`is_limit` lists the cones on $D$ and counts the factorisations of each. `limit` returns the first cone that `is_limit` accepts. Colimits are limits in the opposite category.

**Finite completeness.** A category has every finite limit when it has a terminal object, binary products and equalizers (CWM V.2); `finitely_complete` checks those three and names the first diagram without a limit.

**Exponentials.** $b^a$ with $\mathrm{ev} : b^a \times a \to b$ is universal among arrows $c \times a \to b$ (CWM IV.6). A lattice is cartesian closed exactly when it is a Heyting algebra; a finite lattice is one exactly when it is distributive. The checks hold the subsets of a set, an ordinal and the divisors of 12 to be cartesian closed, and the diamond $M_3$ and the pentagon $N_5$ not to be.

## 5. Presentations

**Definition 5.1.** A *presentation* is a quiver $Q$ and equations $l_i = r_i$ between parallel paths of $Q$. It presents the quotient of the free category on $Q$ by the least congruence containing the equations (CWM II.8).

Whether two paths are equal in that quotient is the word problem of a monoid with several objects, which is undecidable in general (Markov 1947; Post 1947). kategoria attacks it by completion.

**Rules.** Paths with one source and target are ordered by *shortlex*: shorter first, then by their edges in order. This is a well-order compatible with composition. A *rule* $l \to r$ has $l > r$. The rules *reduce* a path by replacing an occurrence of some $l$ by its $r$; reduction ends, since each step decreases the path.

**Completion** (Knuth and Bendix 1970; for words and paths, Book and Otto 1993, ch. 2). Each equation is oriented into a rule. A *critical pair* arises where two left sides overlap or one contains another: the path on which both rules apply has two reducts. Each pair is reduced on both sides; where the normal forms differ, the greater is made a rule that rewrites to the lesser. The procedure ends when every critical pair joins.

**Proposition 5.2.** If completion ends, the rules are terminating and confluent, so every path has exactly one normal form, and two paths are equal in the presented category exactly when their normal forms coincide.

*Proof.* Termination is by the shortlex order. Every critical pair joins, so the system is locally confluent (the critical pair lemma), and a terminating, locally confluent system is confluent (Newman 1942). Every rule is a consequence of the equations, and every equation's sides have one normal form, so the congruence generated by the rules is that of the equations. $\square$

**Derivations.** Each rule carries a derivation of its right side from its left by the *original* equations: for a rule made from a critical pair, the derivation runs back along one reduction to the peak and forward along the other. A reduction of a path is then a derivation in the equations' own terms, and two paths with one normal form are joined by a derivation `check` verifies. `check` replays the steps knowing only the equations; nothing of the completion is trusted.

**Inequality.** `certify` verifies on the rules as they stand that each decreases, each is derived from the equations by its own derivation, and every critical pair joins. By Proposition 5.2 two different normal forms then show two paths unequal.

**The finite category.** When completion ends, the normal forms are the paths no left side occurs in. They are listed breadth first; when they are at most a bound, the category whose arrows are the normal forms and whose composite is the normal form of the concatenation is built. It is a category by Proposition 5.2, and `validate` confirms it.

*Caveat.* Completion need not end even when the word problem is decidable: for the braid monoid $\langle a, b \mid aba = bab \rangle$ in the shortlex order it produces rules without end. The answer is then *undecided* for paths whose normal forms so far differ, and equalities found are still proved.

*Found while checking.* The full subcategory of $\Delta$ on $[0], [1], [2]$ is presented by its eight faces and degeneracies with the twelve cosimplicial identities among them: completion ends with twelve rules and 31 normal forms, and the category built is isomorphic to the one given by monotone maps.

## 6. Set-Valued Functors

A functor $X : \mathcal C \to \mathbf{FinSet}$ is a finite set for each object and a function for each arrow. Read as data, $\mathcal C$ is a schema and $X$ an instance (Spivak 2012).

**Natural transformations** $X \Rightarrow Y$ are found by fixing the image of one element at a time and carrying it along every arrow out of its object: naturality forces the images of the whole orbit.

**Yoneda** (CWM III.2). $\operatorname{Nat}(\mathcal C(a, -), X) \cong X(a)$, by $\alpha \mapsto \alpha_a(1_a)$. `yoneda` lists the transformations and checks that the map is a bijection.

**Limits and colimits.** The limit of $X$ is the set of its sections, the natural transformations $1 \Rightarrow X$; the colimit is the set of classes of elements under $x \sim X(f)\,x$ (CWM III.3, V.1).

**Kan extensions** (CWM X.3, Theorem 1). For $K : \mathcal C \to \mathcal D$:

$$(\operatorname{Lan}_K X)(d) = \operatorname*{colim}_{(c,\; h : Kc \to d)} X(c), \qquad (\operatorname{Ran}_K X)(d) = \lim_{(c,\; h : d \to Kc)} X(c).$$

The left extension at $d$ is the set of triples $(c, h, x)$ modulo $(c, h' \circ Kf, x) \sim (c', h', X(f)x)$; the right is the set of families $s(c, h) \in X(c)$ with $X(f)\,s(c, h) = s(c', Kf \circ h)$. With the pullback $Y \mapsto Y \circ K$ they are the three functors $\Sigma_K \dashv \Delta_K \dashv \Pi_K$. `left_kan_universal` and `right_kan_universal` decide the universal property against a given $Y$: composing with the unit (or the counit) is a bijection between two sets of transformations, both listed.

*Checked.* Along a functor to a point the extensions are the colimit and the limit. $\operatorname{Lan}_K \mathcal C(c, -) \cong \mathcal D(Kc, -)$. Along the inclusion of a subgroup $H \le G$ they are induction and coinduction: a one-point $H$-set induces to the $[G:H]$ cosets and coinduces to one point, and the regular $H$-set coinduces to $|H|^{[G:H]}$ points.

**The classifier of subobjects** (Mac Lane and Moerdijk 1992, ch. I). In $[\mathcal C, \mathbf{Set}]$, $\Omega(c)$ is the set of cosieves on $c$ (sets of arrows out of $c$ closed under composition on the left), and $u : c \to c'$ sends $S$ to $\{g \mid g \circ u \in S\}$. Subfunctors of $X$ correspond to transformations $X \Rightarrow \Omega$ by $x \mapsto \{f \mid X(f)x \in S\}$. `classifies` lists both and checks the correspondence. The subfunctors under inclusion form a Heyting algebra, which `limits::cartesian_closed` confirms as a category.

## 7. Monoidal Theories

**Definition 7.1.** A *signature* is a set of types and a set of generators, each with a list of types in and a list out. *Terms* are built from generators, identities and symmetries by sequence and tensor. A *string diagram* is a set of wires, each with a type, each leaving at most one box and entering at most one, and boxes labelled by generators, with the diagram's own wires in and out in order.

**Theorem 7.2** (Joyal and Street 1991; in the form used here, Bonchi, Gadducci, Kissinger, Sobociński and Zanasi 2022). Two terms are equal in the free symmetric monoidal category on a signature exactly when their string diagrams are isomorphic by a bijection of wires and boxes that keeps types, generators, the order of each box's wires, and the diagram's wires in and out.

`monoidal::same` encodes a diagram as a labelled graph (a vertex for each wire, labelled by its type and its place among the diagram's wires in and out; a vertex for each box, labelled by its generator; an edge for each port, labelled by its side and place) and compares morphe's canonical forms. Where morphe's search gives up, the answer is undecided.

**Models.** A model sends each type to a dimension and each generator to a matrix over a semiring (the integers, the Booleans, or the integers modulo $n$), with the tensor the Kronecker product or the direct sum. Functions between finite sets with the cartesian product, relations, and linear maps are of the first kind; matrices as a PROP of the second. A law holds in a model when both sides evaluate to one matrix.

*Caveat.* A law that holds in one model says nothing of the theory. A law that fails in a model of the other laws shows it does not follow from them. Equality modulo a theory's laws, by rewriting diagrams with convex matches (Bonchi et al. 2022, part II), is planned.

*Checked.* $(2, \wedge, \top)$ with copying is a bialgebra among finite sets and not a Frobenius algebra; copying with its converse is a special commutative Frobenius algebra among relations (Carboni and Walters 1987); addition with copying on a line is a bialgebra over $\mathbb N$ (Lack 2004), a Hopf algebra over $\mathbb Z$ with antipode $-1$, and with antipode $1$ fails the Hopf law over the Booleans and satisfies it modulo 2.

## 8. The Language

A script declares categories, functors, transformations, set-valued functors, theories, models and diagrams, and states claims and questions. Its grammar is written in BNF and read by morphe's reader, so that a statement that is not understood is answered with how far it is right and what could come next. A statement that defines something is answered with the verdict that it is what it is declared to be, and the thing is kept under its name only when it is. Each answer carries a view of what there is to draw, which a work's page may show (`script/README.md`).

## 9. Ontologies

A taxonomy declared as data is read here as a small schema in the sense of §6: its kinds generate a thin category, its registers another, a record is a set-valued functor on the first, and a revision is a functor along which records are carried by the left Kan extension, the $\Sigma$ of functorial data migration (Spivak 2012). The module `ontologies` holds it (decision 0005); it was first written in kybernesis for an ontology of facts and moved here, general.

**Definition 9.1 (ontology).** An *ontology* $O$ consists of

- a finite list of *registers* $r_1 < \dots < r_n$, $n \ge 1$, read as a chain $R$;
- a finite set $K$ of *kinds* with a partial function $p : K \rightharpoonup K$, the *parent*, and a partial function $\rho_0 : K \rightharpoonup R$, the register *stated*;
- a finite set of *axes*, each axis $a$ with a nonempty finite list of *values* $V_a$, *ordered* (a chain, lowest first) or *nominal*, and two sets $\mathrm{App}_a, \mathrm{Req}_a \subseteq K$: the kinds it *applies to* and those for which it is *required*;
- a finite set of *relations* $\ell$ with *ends* $s(\ell), t(\ell) \in K$.

Write $k \le l$ when $l = p^j(k)$ for some $j \ge 0$: $k$ *is a kind of* $l$. The *register* of $k$ is $\rho(k) = \rho_0(p^j k)$ for the least $j$ at which one is stated. An axis *applies* to $k$ when $k \le x$ for some $x \in \mathrm{App}_a$, and is *required* for $k$ when $k \le x$ for some $x \in \mathrm{Req}_a$.

**Definition 9.2 (admission).** $O$ is *admitted* when its *constraints* hold:

- (C1) the names of kinds, axes, relations and registers are distinct, and so are the values of each axis;
- (C2) $\rho$ is defined on every kind;
- (C3) every parent is a declared kind, and $p^j(k) \ne k$ for every $k$ and $j \ge 1$;
- (C4) $\rho(k) \le \rho(p(k))$ wherever $p(k)$ is defined;
- (C5) every axis has values, $\mathrm{App}_a, \mathrm{Req}_a \subseteq K$, and an axis is required only where it applies;
- (C6) the ends of every relation are declared kinds;

and its *categorical claims* hold, each decided on the categories the declaration generates:

- (K1) the free category $\mathbf R$ on the covers $r_i \to r_{i+1}$ is thin;
- (K2) the free category $\mathbf K$ on the arrows $k \to p(k)$ is thin;
- (K3, when one root is required) $\mathbf K$ has a terminal object;
- (K4) $\rho$ extends to a functor $\mathbf K \to \mathbf R$.

The claims are asked only when (C1) to (C6) hold, so that kategoria is never asked about a forest that is not one; otherwise they are undecided, with the reason. `categorical_script` writes the same claims in the language of §8, and the checks hold the session's answers to `verify`'s.

**Proposition 9.3 (the order of kinds).** Under (C3), $\mathbf K$ is finite and thin, and its preorder is $\le$: a partial order in which the upper set $\{l : k \le l\}$ of every kind is a finite chain. If $p$ has a cycle, $\mathbf K$ has infinitely many arrows.

*Proof.* Each kind is the source of at most one generator, so the paths from $k$ are $k \to p(k) \to \dots \to p^j(k)$, one of each length $j$ at which $p^j(k)$ is defined. Without a cycle the kinds $p^j(k)$ are distinct, so $j < |K|$, there is at most one path between two kinds, and there is an arrow $k \to l$ exactly when $k \le l$. Antisymmetry is the absence of cycles, and the upper set of $k$ is the chain of the $p^j(k)$. If $p^m(k) = k$ with $m \ge 1$, the paths of lengths $m, 2m, \dots$ from $k$ to $k$ are distinct arrows. $\square$

*Checked.* Of the $5^4 = 625$ partial functions on four kinds, (C3) accepts $125 = 5^3$, the rooted forests on four labelled vertices (Cayley's $(n+1)^{n-1}$); each generates a thin category with one arrow from each kind to each kind above it, and the other 500 generate more arrows than any bound given.

**Proposition 9.4 (functors between orders).** Let $\mathbf C$ be thin and generated by a set $G$ of arrows, and let $\mathbf D$ be thin. A map $\varphi$ of objects extends to a functor $\mathbf C \to \mathbf D$ exactly when $\mathbf D(\varphi a, \varphi b) \ne \emptyset$ for every generator $a \to b$ in $G$, and then in one way: each arrow $a \to b$ goes to the arrow $\varphi a \to \varphi b$.

*Proof.* A functor sends a generator $a \to b$ to an arrow $\varphi a \to \varphi b$, so the condition is necessary. Conversely, every arrow $a \to b$ of $\mathbf C$ is a composite of generators $a = a_0 \to a_1 \to \dots \to a_m = b$, and composing arrows $\varphi a_{i-1} \to \varphi a_i$ gives an arrow $\varphi a \to \varphi b$; send $a \to b$ to it. Since $\mathbf D$ is thin, identities and composites are kept, and there was no other choice. $\square$

Monotone maps of preorders are their functors (CWM I.2). `extend` builds the functor from the objects alone and fails at the first arrow whose images have none between them; the generators of $\mathbf K$ come before the composites in the order its arrows are listed, so that arrow is a cover. What `extend` builds is verified by `functors::verify`, which shares none of its code.

*Corollary 9.5.* Under (C1) to (C3), (K4) holds exactly when (C4) does. The constraint reads the declaration and the claim is decided on $\mathbf K$ and $\mathbf R$: two routes to one answer.

*Checked.* Of the $3^{10} = 59{,}049$ maps from the ten kinds of the checks' ontology of structures to its three registers, `extend` gives a functor for exactly the 441 that are monotone on the covers, and kategoria's search for functors (Proposition 3.1) finds 441.

**Proposition 9.6 (one root).** Under (C3), $\mathbf K$ has a terminal object exactly when $K$ is not empty and exactly one kind has no parent; the terminal object is that kind.

*Proof.* Let $t$ be terminal, so that $k \le t$ for every $k$. If $t$ had a parent, $t \le p(t) \le t$ would give $p(t) = t$, a cycle; so $t$ is a root. Any root $r$ has $r \le t$ and the upper set $\{r\}$, so $r = t$. Conversely, if $r$ is the only root, the chain above any $k$ is finite and ends at a kind without a parent, which is $r$; so $k \le r$, by one arrow. $\square$

*Checked.* Of the 125 forests on four kinds, 64 have a terminal object (Cayley's $n^{n-1}$ rooted trees), exactly those with one root.

**Records.** A *record* holds *facts*, each with an identifier, a kind and values on some axes, and *links*, each a relation with the identifiers of two facts. It *fits* $O$ when the identifiers are present and distinct, every kind is in $K$, every value lies on an axis that applies to its fact's kind and is one of its values, every required axis is given, and every link's relation is in $O$, joins two facts the record holds, and has $\operatorname{kind}(x) \le s(\ell)$ and $\operatorname{kind}(y) \le t(\ell)$. `problems` names every way a record fails, and `fits` answers with a verdict whose evidence is the problems.

**Definition 9.7 (a record as a set-valued functor).** For a record $r$ whose kinds lie in $K$, let $X_r : \mathbf K \to \mathbf{FinSet}$ send $k$ to $\{x : \operatorname{kind}(x) \le k\}$ and the arrow $k \le l$ to the inclusion; it is a functor since $\le$ is transitive (`copresheaf`).

**Definition 9.8 (revision).** A *mapping* $m$ from $O$ to $O'$ is a map of kinds $m_K$, a map of values $m_a$ for each axis, and a partial map of relations $m_\ell$, undefined on the relations dropped; each is the identity on the names it does not write. The *revision* $(O, O', m)$ is *admitted* when $O$ and $O'$ are and

- (R1) $O'$ is a later version of $O$, and $m$ maps the one version to the other;
- (R2) $m_K : K \to K'$ is total, and $\rho' \circ m_K = \rho$;
- (R3) for each axis $a$ of both, $m_a : V_a \to V'_a$ is total;
- (R4) for each relation $\ell$ not dropped, $m_\ell(\ell)$ is a relation of $O'$, with $m_K s(\ell) \le' s'(m_\ell \ell)$ and $m_K t(\ell) \le' t'(m_\ell \ell)$;
- (R5, when fixed kinds $F$ are given) $m_K f = f$ for every $f \in F$, and $\varphi'(m_K k) = \varphi(k)$ for every kind, where $\varphi(k)$ is the least kind of $F$ at or above $k$, or none: every kind keeps the fixed kind it *reduces to*;

and, decided by kategoria,

- (R6) for each axis ordered in both versions, $m_a$ extends to a functor between the chains of values;
- (R7) $m_K$ extends to a functor $\mathbf K \to \mathbf K'$.

The record *carried* along the revision, $m_* r$, has the facts of $r$ with the kinds $m_K(\operatorname{kind} x)$, each value $v$ on an axis $a$ of $O'$ that applies to the new kind as $m_a(v)$, and the links whose relations are not dropped, renamed (`migrate`). Every value and link left behind is named.

**Proposition 9.9 (what a revision keeps of the registers).** Under (R2) and (R7), $\rho' \circ m_K = \rho$ as functors $\mathbf K \to \mathbf R$, when the two versions declare the same registers.

*Proof.* The two functors agree on objects by (R2), and a functor into a thin category is fixed by its objects (Proposition 9.4). $\square$

**Proposition 9.10 (carrying is the left Kan extension).** Let $m_K$ satisfy (R2) and (R7), and let the kinds of $r$ lie in $K$ with distinct identifiers. Then $X'_{m_* r} \cong \operatorname{Lan}_{m_K} X_r$, by the isomorphism that sends the class of $(k, h, x)$ to the fact $x$.

*Proof.* By §6, $(\operatorname{Lan}_{m_K} X_r)(k')$ is the set of triples $(k, h : m_K k \to k', x)$ with $x \in X_r(k)$, modulo $(k, h \circ m_K f, x) \sim (l, h, X_r(f)\,x)$ for $f : k \to l$; here $X_r(f)$ fixes the fact. A triple $(k, h, x)$ has $\operatorname{kind}(x) \le k$, so $m_K(\operatorname{kind} x) \le m_K k \le k'$: the triple $(\operatorname{kind} x, h', x)$ exists, and it is identified with $(k, h, x)$ along $\operatorname{kind}(x) \le k$. Identifications fix the fact, so two triples share a class exactly when they carry one fact. The classes at $k'$ are therefore the facts $x$ with $m_K(\operatorname{kind} x) \le k'$, which is $X'_{m_* r}(k')$, and on both sides an arrow $k' \le k''$ acts by inclusion. $\square$

*Checked.* `carried_as_extension` builds the comparison from the unit and the action of `sets::left_kan`, and verifies that it is well defined, a bijection at every kind and natural (`sets::natural`), on the checks' revision and on one that merges two kinds.

**Proposition 9.11 (what carrying keeps and what it loses).** Let $(O, O', m)$ be admitted and let $r$ fit $O$. Then

- (a) every fact is carried, with its identifier;
- (b) a value of a fact on an axis is carried exactly when the axis is in $O'$ and applies to the fact's new kind, and then as one of its values; every other value is named as lost;
- (c) a link is carried exactly when its relation is not dropped, and the carried link is typed in $O'$;
- (d) every way in which $m_* r$ fails $O'$ is a value that $O'$ requires and the fact lacks.

*Proof.* (a) $m_K$ is total by (R2). (b) By construction; the value lies in $V'_a$ by (R3). (c) From $\operatorname{kind}(x) \le s(\ell)$, (R7) gives $m_K \operatorname{kind}(x) \le m_K s(\ell)$, and (R4) gives $m_K s(\ell) \le' s'(m_\ell \ell)$; the same holds for $t$. (d) The identifiers are unchanged; the kinds lie in $K'$ by (R2); the values lie on axes that apply, among their values, by (b); the links have relations of $O'$ by (R4), join facts held by (a), and are typed by (c). What remains is a required axis not given. $\square$

*Checked.* Of the 96 one-fact records that fit the checks' version 1 (each kind, with every value or none on each axis that applies), every one carried to version 2 fails it only by lacking what version 2 requires (the 8 groups without a class); every link of a kept relation between kinds beneath its ends stays typed.

**Proposition 9.12 (order kept).** For an axis ordered in both versions, and two facts whose values $u \le v$ on it are carried, $m_a(u) \le m_a(v)$.

*Proof.* (R6) and Proposition 9.4: $m_a$ is monotone. $\square$

*Remark.* Values may merge: the order is kept, and strictness may be lost.

**Proposition 9.13 (roots kept).** Let $F$ be the roots of $O$, each also a root of $O'$, and let $m_K$ be a functor that sends each to itself. Then (R5) holds: every kind, and so every fact, keeps the root above it.

*Proof.* $\varphi(k)$ is the root above $k$. From $k \le \varphi(k)$ follows $m_K k \le m_K \varphi(k) = \varphi(k)$, a root of $O'$; in a forest the upper set of $m_K k$ is a chain ending at one root, so the only kind of $F$ at or above $m_K k$ is $\varphi(k)$. $\square$

*Remark.* For fixed kinds other than the roots, (R5) asks more than that they be fixed, even when they are closed upwards and ordered alike in both versions. With $\mathrm{Top} > A > Q$ and $A > B$ in version 1, and $B$ moved beneath $Q$ in version 2, the identity is a functor that fixes $\{\mathrm{Top}, A, Q\}$, yet $B$ reduces to $A$ before and to $Q$ after. So (R5) is checked kind by kind; it is what a taxonomy needs whose declared kinds must keep the primitive kind they reduce to.

**The language.** An ontology and a mapping are scripts of one statement a line, read by morphe's BNF reader and printed back (`print`, `print_mapping`), so that a statement not understood is answered with its line and what could come next; a version that does not fit in 64 bits is refused, never wrapped (invariant 7).

## 10. References

- Aristotle. *Categories*.
- Book, R. V., Otto, F. (1993). *String-Rewriting Systems*. Springer.
- Bonchi, F., Gadducci, F., Kissinger, A., Sobociński, P., Zanasi, F. (2022). String diagram rewrite theory I: rewriting with Frobenius structure. *Journal of the ACM* 69(2); II: rewriting with symmetric monoidal structure. *Mathematical Structures in Computer Science* 32(4).
- Carboni, A., Walters, R. F. C. (1987). Cartesian bicategories I. *Journal of Pure and Applied Algebra* 49.
- Cayley, A. (1889). A theorem on trees. *Quarterly Journal of Pure and Applied Mathematics* 23.
- Eilenberg, S., Mac Lane, S. (1945). General theory of natural equivalences. *Transactions of the American Mathematical Society* 58.
- Joyal, A., Street, R. (1991). The geometry of tensor calculus I. *Advances in Mathematics* 88.
- Knuth, D. E., Bendix, P. B. (1970). Simple word problems in universal algebras. In *Computational Problems in Abstract Algebra*. Pergamon.
- Lack, S. (2004). Composing PROPs. *Theory and Applications of Categories* 13.
- Mac Lane, S. (1998). *Categories for the Working Mathematician*, 2nd ed. Springer.
- Mac Lane, S., Moerdijk, I. (1992). *Sheaves in Geometry and Logic*. Springer.
- Newman, M. H. A. (1942). On theories with a combinatorial definition of "equivalence". *Annals of Mathematics* 43.
- Spivak, D. I. (2012). Functorial data migration. *Information and Computation* 217.
