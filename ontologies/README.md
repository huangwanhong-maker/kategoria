# Ontologies

Status: **draft** (2026-11-27). Module `kategoria::ontologies` ([decision 0005](../development/decisions/0005-ontologies.md)).

## 1. Concepts

A taxonomy declared as data is a small schema. Its kinds generate a thin category, its registers another, a record is a set-valued functor on the first, and a revision is a functor along which records are carried by the left Kan extension (Spivak 2012). This module holds that machinery for any library that declares a taxonomy: what the kinds and registers mean is the user's.

An ontology declares:

- **registers,** a chain of levels, lowest first;
- **a forest of kinds,** each a kind of its parent, each in a register (inherited unless stated), a kind's register at or below its parent's;
- **axes,** nominal or ordered, applying to kinds and everything beneath them, and required for some of them;
- **relations,** typed by the kinds of their ends.

It is admitted when two things hold:

- **its constraints,** read off the declaration: names distinct, every kind in a register, kinds a forest, registers in order along it, axes and relations on declared kinds;
- **its categorical claims,** decided by kategoria on the categories the declaration generates: the registers and the kinds are orders (the free categories on their covers and parents are thin), the register of a kind is a functor of the two orders, and, when asked, the kinds have one root (a terminal object).

A record of members (facts) is held to an ontology, and every problem is named. Read as a set-valued functor, it sends each kind to the members beneath it.

A revision is a second ontology with a mapping. It is admitted when:

- every old kind, value and relation has an image;
- each kind keeps its register;
- each relation's image contains the images of its ends;
- when fixed kinds are given, each is sent to itself and every kind keeps the fixed kind it reduces to;
- kategoria decides that the map of each ordered axis's values is a functor of their chains, and the map of kinds a functor of their orders.

Records are carried along an admitted revision by relabelling, which is the left Kan extension of the record along the map of kinds. What the revision does not keep is said, and what it now requires and the record lacks is named.

The theory, with every proposition proved and held by a check, is [docs/theory.md §9](../docs/theory.md). kybernesis's ontology of facts stands on this module (its decision 0007).

## 2. Content

- `ontology.hpp`: `Kind`, `Axis`, `Relation`, `Ontology` (with `register_of`, `beneath`, `applies`, `required`, `roots`, `reduces_to`), `Mapping`, `Fault`; the language: `read`, `print`, `read_mapping`, `print_mapping`.
- `admission.hpp`: `Check`, `all_of`, `Requirements` (`one_root`, `most_arrows`); `constraints`; `registers_category`, `kinds_category`; `Extension`, `extend` (a functor between thin categories from its objects); `categorical_script`; `Verification`, `verify`.
- `records.hpp`: `Fact`, `Link`, `Record`, `Problem`; `problems`, `fits`, `rank`; `copresheaf` (a record as a set-valued functor on the order of kinds).
- `revision.hpp`: `image_kind`, `image_value`, `image_relation`; `Conditions` (`requirements`, `fixed`); `KindsMap`, `kinds_map`; `revision_script`; `Admission`, `admit`; `Migrated`, `migrate`; `carried_as_extension`.
- `ontologies.hpp`: all of the above.

The language, one statement a line, `#` a comment:

```
ontology <Name> version <Integer>
registers <R> < <R> < ...
kind <Name> [under <Parent>] [in <Register>]
axis <name> : <value>, <value>, ...
ordered axis <name> : <value> < <value> < ...
applies <axis> to <Kind>, ...
requires <axis> for <Kind>, ...
relation <name> : <Kind> -> <Kind>

revision <Name> from <Integer> to <Integer>
map kind <Old> -> <New>
map value <axis> <old> -> <new>
map relation <old> -> <new>
drop relation <old>
```

*Caveat.*
- **Forests.** A kind has one parent, so a member is classified once; a kind of two kinds is not declared.
- **Size.** The order of kinds is built whole, up to `most_arrows` arrows (5,000 by default); past that the categorical claims are undecided, and say so.

## 3. Checks

38 (`tests/check_ontologies.cpp`), on an ontology of mathematical structures (registers of size; groups, lattices and their kinds; how far a group is from commuting, as an ordered axis), an invented revision of it, and small ontologies built in the checks:

- **The language:** both versions and the mapping read and print back to themselves; a statement that does not read is refused with its line; a version past 64 bits is refused, never wrapped; a statement of the other kind is refused by name.
- **Admission:** version 1 admitted, kategoria's script session answering its claims alike; one root found when asked; a kind of finite group of any size, a kind beneath itself, a kind of an undeclared kind, an axis required where it does not apply, each refused by its constraint without asking kategoria; a second root admitted as a forest and refused only when one root is asked.
- **Propositions 9.3 and 9.6, exhaustively:** of the 625 parents on four kinds, 125 forests (Cayley's 5³), each generating a thin order, the other 500 arrows without end; 64 with a terminal object (4³), exactly those with one root.
- **Proposition 9.4, exhaustively:** of the 59,049 maps of ten kinds to three registers, `extend` gives a functor for exactly the 441 monotone on the covers, as many as kategoria's search for functors finds.
- **Records:** one that fits; one with each of eight problems named; a record as a set-valued functor.
- **Revisions:** the revision admitted and its script session agreeing; the registers kept as functors; its nine changes said; refusals for a register moved, a map of kinds that is no functor (at the arrow named), an ordered axis reversed, a relation that does not contain its image; fixed kinds kept, and a kind moved beneath another fixed kind refused although its map of kinds is a functor.
- **Carrying:** what is renamed, lost and lacking named; carrying the left Kan extension, also where two kinds merge; the 96 one-fact records that fit lacking, once carried, only what the revision requires; the order of values kept.
