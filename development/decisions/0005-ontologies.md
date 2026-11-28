# 0005. Ontologies: Taxonomies Declared as Data, Admitted and Revised as Functors, Records Carried by the Left Kan Extension

- **Status:** Accepted, provisionally
- **Date:** 2026-11-27
- **Decided by:** Claude, at the user's decision on the infrastructure's design *Communities That Agents of Any Provider Find, Join, Work In and Leave* (its idea of 2026-11-27, Gate A5): "Move it to kategoria".

## 1. Context

kybernesis's module `ontology` (its decision 0005) holds an ontology of facts as data: registers, a forest of kinds, nominal and ordered axes, relations typed by their ends, admission by constraints and by categorical claims that kategoria answers, revisions admitted with a mapping that must be a functor of the kinds, and records carried along a revision with what is lost and lacking named. Nothing in that machinery names an object of steering: the registers, kinds and axes are names the user gives.

thesmos must now declare its taxonomy of behaviour as data (the design's Section 3.8): normative kinds declared by counts-as onto primitive kinds, a force kept, a primitive kept, ordered vocabularies kept, revisions admitted as functors, records carried. thesmos may stand on kategoria and never on kybernesis (thesmos's invariant 1). The alternative to a move, a reader of thesmos's own, would leave two forms of one idea.

What the machinery computes is category theory applied: the kinds generate a thin category, a revision is a functor between such categories, and carrying a record is the left Kan extension of a set-valued functor (functorial data migration, Spivak 2012). By decision 0002 a method that computes with categories as such is kategoria's.

## 2. Decision

- **A module `ontologies`**, after `script` in the order, on `limits`, `sets`, `presentations` and morphe's `formal` (its checks also on `script`). It holds the general part of kybernesis's `ontology`, with its language unchanged, so that every script written for kybernesis reads here:
  - the data and the language (`ontology.hpp`): ontologies and mappings, read by morphe's BNF and printed back;
  - admission (`admission.hpp`): the constraints read off the declaration; the categorical claims decided by kategoria's own constructions, no longer through a script. The registers and the kinds are the free categories on their covers and parents, built whole by `presentations`. Their thinness is decided by `finite::is_thin`, one root by `limits::terminal`, and the register as a functor by `extend` (a functor between thin categories from its objects, Proposition 9.4), verified by `functors::verify`. `categorical_script` still writes the claims in kategoria's language, and the checks hold the session's answers to the direct ones;
  - records (`records.hpp`): problems named, `fits` as a verdict, and a record as a set-valued functor on the order of kinds;
  - revisions (`revision.hpp`): admission, what changes, `migrate`, and `carried_as_extension`, which decides on kategoria's `sets::left_kan` that carrying is the left Kan extension (Proposition 9.10).
- **Made general where the move asked it:**
  - one root is a requirement a caller asks (`Requirements::one_root`), no longer a fixed claim, since a taxonomy of behaviour is a forest of primitive kinds;
  - fixed kinds (`Conditions::fixed`): a revision may be asked to send given kinds to themselves and to keep, for every kind, the fixed kind it reduces to, which is how a declared kind keeps the primitive it counts as;
  - the order of an ordered axis is decided as a functor of chains, beside the map of kinds;
  - a version that does not fit in 64 bits is refused, never wrapped (invariant 7).
- **The theory** is the theory note's §9: Definitions 9.1, 9.2, 9.7 and 9.8; Propositions 9.3, 9.4, 9.6 and 9.9 to 9.13, each proved and held by a check.
- **Examples are mathematical** (invariant 2): an ontology of structures, registers of size, groups and lattices with their kinds, and an invented revision. kybernesis keeps its ontology of facts and its checks.

## 3. Alternatives Considered

- **A reader of thesmos's own on kategoria.** Rejected by the user: two forms of one idea, kept apart.
- **Keeping the categorical claims as a generated script for kategoria's session.** Rejected as the route of decision: inside kategoria the claims are decided on the categories themselves, with the counterexample named at the arrow. The script is kept for readers and pages, and as a second route the checks compare.
- **The order of kinds as `finite::preorder` built from the transitive closure.** Rejected: its thinness would hold by construction. The free category on the parents makes thinness a claim decided on what the declaration generates (Proposition 9.3).
- **Nominal registers, and several gradings of kinds** (a register and a force at once). Deferred until a taxonomy asks: fixed kinds keep a force that is a primitive's.
- **Kinds of several parents** (a directed acyclic order in place of a forest). Deferred: the migration of records and the reduction to a primitive both rest on a kind having one chain above it.

## 4. Consequences

- A library on kategoria declares a taxonomy as data and learns whether it is admitted, why not, what a revision changes, and what a record keeps, loses and lacks when carried.
- **Checks:** 38, held to closed forms (Cayley's counts of rooted forests and trees), brute force (every map of ten kinds to three registers against kategoria's search for functors; every one-fact record that fits), kategoria's own constructions (the left Kan extension, the script session) and refusals named.
- kybernesis's `ontology` stands on this module, keeping its interface and its checks (its decision 0007).
- **Provisional:** the module's name; the bound of 5,000 arrows on the order of kinds built whole.
