// Checks of kategoria/ontologies (decision 0005), on an ontology of mathematical structures, an invented revision of it, and
// small ontologies built in the checks. Every example is mathematical.
//
// - The language: both versions read and print back to themselves, as does the mapping; a statement that does not read is
//   refused with its line; a version past 64 bits is refused, never wrapped; a statement of the other kind is refused by name.
// - Admission: version 1 is admitted, its six constraints holding and kategoria answering its categorical claims, and kategoria's
//   script session answers them alike; asked for one root, it has one. A kind of finite group of any size, a kind beneath
//   itself, a kind of an undeclared kind and an axis required where it does not apply are each refused by the constraint that
//   names the fault, and kategoria is not asked; a second root is a forest, refused only when one root is asked.
// - Propositions 9.3 and 9.6, exhaustively: of the 625 parents on four kinds, 125 are forests (Cayley's (n+1)^(n-1)), each
//   generating a thin order with one arrow from each kind to each kind above it, and the other 500 generate arrows without
//   end; 64 have a terminal object (n^(n-1)), exactly those with one root.
// - Proposition 9.4, exhaustively: of the 59,049 maps of version 1's kinds to its registers, extend gives a functor exactly for
//   those monotone on the covers, as many as kategoria's search for functors finds (Proposition 3.1).
// - Records: a record of structures fits; a record that does not has each problem named; read as a set-valued functor, it is
//   one, every fact beneath the root.
// - Revisions: the revision is admitted, kategoria deciding that its maps of kinds and of values are functors, and its script
//   session finds the same functor of kinds; the registers are kept as functors (Proposition 9.9); what it changes is said by
//   name; revisions that move a kind's register, that are
//   no functor (at the arrow named), that reverse an ordered axis, or whose relation does not contain its image are refused;
//   fixed kinds are kept, the root among them (Proposition 9.13), and a revision that moves a kind beneath another fixed kind
//   is refused although its map of kinds is a functor.
// - Carrying: a record carried along the revision, with what is renamed, lost and lacking named; carrying is the left Kan
//   extension of the record along the map of kinds (Proposition 9.10), also where two kinds merge; of the 96 one-fact records
//   that fit version 1, the carried records lack only what version 2 requires, and every link stays typed (Proposition 9.11);
//   the order of values is kept (Proposition 9.12).

#include <kategoria/ontologies/ontologies.hpp>
#include <kategoria/script/session.hpp>

#include <calx/verification/check.hpp>

#include <string>
#include <vector>

using namespace kategoria::ontologies;

namespace {

const char* const structures_1 = R"(# The ontology of structures, version 1: kinds of mathematical structure, each in a register of size; the axes on which a
# structure is described; the relations between structures. An example for kategoria's checks.
ontology structures version 1
registers Finite < Countable < Any

kind Structure in Any
kind Magma under Structure
kind Monoid under Magma
kind Group under Monoid
kind FiniteGroup under Group in Finite
kind CyclicGroup under Group in Countable
kind Order under Structure
kind Lattice under Order
kind Chain under Lattice
kind FiniteChain under Chain in Finite

# How far a group is from commuting; how a structure is given; whether a lattice is distributive.
ordered axis class : abelian < nilpotent < solvable < arbitrary
axis given_by : table, generators, formula
axis distributive : yes, no
applies class to Group
applies given_by to Structure
applies distributive to Lattice
requires class for FiniteGroup
requires distributive for Lattice

relation acts_on : Group -> Structure
relation quotient_of : Group -> Group
relation embeds : Order -> Order
)";

const char* const structures_2 = R"(# The ontology of structures, version 2: a revision of version 1, invented to exercise revisions. Semigroups and abelian
# groups are added, orders are called posets, a group's class gains supersolvable and is now required, how a structure is
# given is no longer recorded, modularity is, quotients are images, and embeddings are no longer linked.
ontology structures version 2
registers Finite < Countable < Any

kind Structure in Any
kind Magma under Structure
kind Semigroup under Magma
kind Monoid under Semigroup
kind Group under Monoid
kind AbelianGroup under Group
kind FiniteGroup under Group in Finite
kind CyclicGroup under AbelianGroup in Countable
kind Poset under Structure
kind Lattice under Poset
kind Chain under Lattice
kind FiniteChain under Chain in Finite

ordered axis class : abelian < nilpotent < supersolvable < solvable < any
axis distributive : yes, no
axis modular : yes, no
applies class to Group
applies distributive to Lattice
applies modular to Lattice
requires class for Group
requires distributive for Lattice

relation acts_on : Group -> Structure
relation image_of : Group -> Group
relation subgroup_of : Group -> Group
)";

const char* const structures_1_to_2 = R"(# The mapping of structures version 1 to version 2: names that are the same need no line.
revision structures from 1 to 2
map kind Order -> Poset
map value class arbitrary -> any
map relation quotient_of -> image_of
drop relation embeds
)";

bool says(const std::vector<std::string>& xs, const std::string& part) {
  for (const auto& x : xs)
    if (x.find(part) != std::string::npos) return true;
  return false;
}

bool names(const std::vector<Problem>& ps, const std::string& part) {
  for (const auto& p : ps)
    if ((p.where + ": " + p.what).find(part) != std::string::npos) return true;
  return false;
}

std::string failing(const std::vector<Check>& checks) {
  for (const auto& c : checks)
    if (!c.verdict.holds()) return c.name + ": " + c.verdict.reason;
  return "";
}

const Check* named(const std::vector<Check>& checks, const std::string& name) {
  for (const auto& c : checks)
    if (c.name == name) return &c;
  return nullptr;
}

// What kategoria's script session answers a script: the status of the first statement that does not hold, or "holds".
std::string session_status(const std::string& script) {
  kategoria::script::Session session;
  const auto outcomes = session.run(script);
  for (const auto& o : outcomes.items())
    if (const auto* st = o.get("status"); st && st->text() != "holds") return st->text();
  return "holds";
}

}  // namespace

int main() {
  calx::verification::Suite s;
  Requirements root;
  root.one_root = true;

  // ---- The language ----
  const auto r1 = read(structures_1), r2 = read(structures_2);
  s.require("both versions of the ontology of structures read", r1.ok() && r2.ok(), r1.ok() ? (r2.ok() ? "" : r2.faults[0].message) : r1.faults[0].message);
  const Ontology& o1 = r1.ontology;
  const Ontology& o2 = r2.ontology;
  s.require("an ontology prints back to itself", read(print(o1)).ontology == o1 && read(print(o2)).ontology == o2);
  const auto mr = read_mapping(structures_1_to_2);
  const Mapping& m = mr.mapping;
  s.require("the mapping reads, and prints back to itself", mr.ok() && read_mapping(print_mapping(m)).mapping == m, mr.ok() ? "" : mr.faults[0].message);
  {
    const auto bad = read("ontology x version 1\nregisters A < B\nkind Top in B\nkind Odd undr Top\n");
    s.require("a statement that does not read is refused with its line", !bad.ok() && bad.faults[0].line == 4, bad.ok() ? "" : bad.faults[0].message);
    const auto huge = read("ontology x version 99999999999999999999\nregisters A\nkind Top in A\n");
    s.require("a version that does not fit in 64 bits is refused, never wrapped", !huge.ok() && huge.faults[0].message.find("64 bits") != std::string::npos && huge.ontology.version == 0,
              huge.ok() ? "read" : huge.faults[0].message);
    const auto mixed = read("ontology x version 1\nregisters A\nkind Top in A\ndrop relation r\n");
    const auto mixed_map = read_mapping("revision x from 1 to 2\nkind Top in A\n");
    s.require("a statement of a revision in an ontology, or of an ontology in a revision, is refused by name",
              !mixed.ok() && mixed.faults[0].message.find("revision") != std::string::npos && !mixed_map.ok() && mixed_map.faults[0].message.find("ontology") != std::string::npos);
  }

  // ---- Admission ----
  const auto v1 = verify(o1);
  s.require("version 1 is admitted: its six constraints hold and kategoria answers its three categorical claims", v1.admitted() && v1.checks.size() == 9 && v1.checks.back().kind == "category", failing(v1.checks));
  {
    const auto vr = verify(o1, root);
    const Check* c = named(vr.checks, one_root_claim);
    s.require("asked for one root, version 1 has one: Structure is a terminal object of its kinds", vr.admitted() && vr.checks.size() == 10 && c && c->verdict.piece("witness") == "Structure", failing(vr.checks));
    s.require("version 2 is admitted, with one root", verify(o2, root).admitted(), failing(verify(o2, root).checks));
    s.require("kategoria's script session answers the categorical claims alike", session_status(categorical_script(o1, root)) == "holds" && session_status(categorical_script(o2, root)) == "holds");
  }
  {
    Ontology up = o1;
    up.kinds.push_back({"LargeGroup", "FiniteGroup", "Any"});
    const auto vu = verify(up);
    s.require("a kind of finite group of any size is refused by the register constraint, and kategoria is not asked",
              !vu.admitted() && failing(vu.checks).find(register_constraint) != std::string::npos && !vu.checks.back().verdict.holds() && !vu.checks.back().verdict.fails(), failing(vu.checks));
    Ontology loop = o1;
    loop.kinds.push_back({"Left", "Right", "Any"});
    loop.kinds.push_back({"Right", "Left", "Any"});
    const auto vl = verify(loop);
    s.require("a kind beneath itself is refused, and kategoria is not asked about a forest that is not one",
              !vl.admitted() && failing(vl.checks).find("beneath itself") != std::string::npos && !vl.checks.back().verdict.holds() && !vl.checks.back().verdict.fails(), failing(vl.checks));
    Ontology orphan = o1;
    orphan.kinds.push_back({"Stray", "Nowhere", "Any"});
    s.require("a kind of an undeclared kind is refused", !verify(orphan).admitted() && failing(verify(orphan).checks).find("Nowhere") != std::string::npos, failing(verify(orphan).checks));
    Ontology loose = o1;
    for (auto& a : loose.axes)
      if (a.name == "class") a.requires_.push_back("Lattice");
    s.require("an axis required where it does not apply is refused", !verify(loose).admitted() && failing(verify(loose).checks).find("does not apply") != std::string::npos, failing(verify(loose).checks));
    Ontology two = o1;
    two.kinds.push_back({"Space", "", "Any"});
    const auto vt = verify(two, root);
    const Check* c = named(vt.checks, one_root_claim);
    s.require("a second root makes a forest, admitted; asked for one root, kategoria refuses it, as its script session does",
              verify(two).admitted() && !vt.admitted() && c && c->verdict.fails() && c->verdict.reason.find("Structure and Space are roots") != std::string::npos &&
                  session_status(categorical_script(two, root)) == "fails",
              c ? c->verdict.reason : "no such check");
  }
  {
    // Every parent function on four kinds: a parent or none for each.
    std::size_t forests = 0, terminals = 0, thin = 0, unbounded = 0, counted = 0, agree = 0, total = 0;
    const std::vector<std::string> k = {"K0", "K1", "K2", "K3"};
    for (std::size_t code = 0; code < 625; code++) {
      Ontology o;
      o.name = "p", o.version = 1, o.registers = {"R"};
      std::size_t c = code;
      for (std::size_t i = 0; i < 4; i++, c /= 5) o.kinds.push_back({k[i], c % 5 == 4 ? std::string() : k[c % 5], "R"});
      total++;
      const bool forest = constraints(o)[2].verdict.holds();
      if (!forest) {
        try {
          (void)kinds_category(o, 64);
        } catch (const std::length_error&) {
          unbounded++;
        }
        continue;
      }
      forests++;
      const Category K = kinds_category(o, 64);
      thin += kategoria::finite::is_thin(K);
      std::size_t arrows = 0;
      for (const auto& x : o.kinds)
        for (const auto& y : o.kinds) arrows += o.beneath(x.name, y.name);
      counted += K.size() == arrows;
      const bool terminal = kategoria::limits::terminal(K).verdict.holds();
      terminals += terminal;
      agree += terminal == (o.roots().size() == 1);
    }
    s.require("of the 625 parents on four kinds, 125 are forests (Cayley's 5^3), each generating a thin order with one arrow from each kind to each kind above it; the other 500 generate arrows without end (Proposition 9.3)",
              total == 625 && forests == 125 && thin == 125 && counted == 125 && unbounded == 500,
              std::to_string(forests) + " forests, " + std::to_string(thin) + " thin, " + std::to_string(unbounded) + " unbounded");
    s.require("of the 125 forests, 64 have a terminal object (Cayley's 4^3), exactly those with one root (Proposition 9.6)", terminals == 64 && agree == 125,
              std::to_string(terminals) + " terminal, " + std::to_string(agree) + " agree");
  }
  {
    const Category K = kinds_category(o1), R = registers_category(o1);
    std::size_t monotone = 0, extended = 0, agree = 0;
    std::vector<Index> image(o1.kinds.size(), 0);
    for (std::size_t code = 0; code < 59049; code++) {
      std::size_t c = code;
      for (std::size_t i = 0; i < image.size(); i++, c /= 3) image[i] = static_cast<Index>(c % 3);
      bool covers = true;
      for (std::size_t i = 0; i < o1.kinds.size(); i++)
        if (!o1.kinds[i].parent.empty()) covers = covers && image[i] <= image[K.object(o1.kinds[i].parent)];
      const bool e = extend(K, R, image, "F").verdict.holds();
      monotone += covers, extended += e, agree += covers == e;
    }
    const auto found = kategoria::functors::count_functors(K, R);
    s.require("of the 59,049 maps of version 1's kinds to its registers, extend gives a functor exactly for those monotone on the covers, as many as kategoria's search finds (Proposition 9.4)",
              agree == 59049 && extended == monotone && found == monotone && monotone > 0,
              std::to_string(monotone) + " monotone, " + std::to_string(extended) + " extended, " + std::to_string(found) + " found");
  }

  // ---- Records ----
  Record rec;
  rec.facts = {{"z4", "CyclicGroup", "Z/4", {{"class", "abelian"}, {"given_by", "generators"}}},
               {"z2", "CyclicGroup", "Z/2", {{"class", "abelian"}, {"given_by", "generators"}}},
               {"z", "CyclicGroup", "the integers under addition", {{"given_by", "generators"}}},
               {"s3", "FiniteGroup", "S3", {{"class", "solvable"}, {"given_by", "table"}}},
               {"f2", "Group", "the free group on two generators", {{"class", "arbitrary"}, {"given_by", "generators"}}},
               {"m3", "Lattice", "M3, the diamond", {{"distributive", "no"}, {"given_by", "table"}}},
               {"two", "FiniteChain", "the chain of two elements", {{"distributive", "yes"}}},
               {"n", "Monoid", "the natural numbers under addition", {{"given_by", "formula"}}}};
  rec.links = {{"quotient_of", "z2", "z4"}, {"quotient_of", "z2", "s3"}, {"acts_on", "s3", "m3"}, {"embeds", "two", "m3"}};
  s.require("a record of structures that fits the ontology has no problem", fits(o1, rec).holds(), fits(o1, rec).reason);
  {
    Record bad = rec;
    bad.facts.push_back({"a4", "FiniteGroup", "A4", {{"given_by", "table"}}});
    bad.facts.push_back({"n5", "Lattice", "N5, the pentagon", {{"distributive", "maybe"}}});
    bad.facts.push_back({"m3b", "Lattice", "M3 again", {{"class", "abelian"}, {"distributive", "no"}}});
    bad.facts.push_back({"zr", "Ring", "the integers as a ring", {}});
    bad.facts.push_back({"z4", "CyclicGroup", "Z/4 again", {{"class", "abelian"}}});
    bad.links.push_back({"acts_on", "m3", "z4"});
    bad.links.push_back({"contains", "s3", "z2"});
    bad.links.push_back({"embeds", "two", "nowhere"});
    const auto ps = problems(o1, bad);
    const auto v = fits(o1, bad);
    s.require("a record that does not fit has each problem named",
              names(ps, "class is required for FiniteGroup") && names(ps, "maybe is no value of distributive") && names(ps, "class does not apply to Lattice") && names(ps, "Ring is not in the ontology") &&
                  names(ps, "its id is given twice") && names(ps, "Lattice is not a kind of Group") && names(ps, "contains is no relation") && names(ps, "a fact the record does not hold") && v.fails() &&
                  v.evidence.size() == ps.size(),
              std::to_string(ps.size()) + " problems");
  }
  {
    const Category K = kinds_category(o1);
    const auto X = copresheaf(o1, K, rec);
    const Index top = K.object("Structure"), leaf = K.object("FiniteChain"), group = K.object("Group");
    s.require("read as a set-valued functor on the order of kinds, the record is one: every fact beneath the root, the chain alone at FiniteChain, five facts at Group",
              kategoria::sets::verify(K, X).holds() && X.size(top) == rec.facts.size() && X.size(leaf) == 1 && X.elements[leaf][0] == "two" && X.size(group) == 5);
  }

  // ---- Revisions ----
  Conditions cond;
  cond.requirements = root;
  const auto ad = admit(o1, o2, m, cond);
  {
    const Check* order = named(ad.checks, order_kept);
    s.require("the revision is admitted, kategoria deciding that the map of kinds and the map of the ordered axis's values are functors",
              ad.admitted() && ad.checks.back().name == kinds_functor && ad.checks.back().verdict.holds() && order && order->verdict.holds(), ad.verdict.reason);
    s.require("kategoria's script session finds the same functor of kinds", session_status(revision_script(o1, o2, m)) == "holds");
    {
      // The registers as functors: version 2's register after the map of kinds is version 1's register.
      const Category R = registers_category(o1);
      auto rho = [&](const Ontology& o, const Category& K) {
        std::vector<Index> image;
        for (const auto& k : o.kinds) image.push_back(static_cast<Index>(o.register_index(o.register_of(k.name))));
        return extend(K, R, image, "the register");
      };
      const auto km = kinds_map(o1, o2, m);
      const auto r1 = rho(o1, km.from), r2 = rho(o2, km.to);
      bool equal = r1.functor && r2.functor && km.extension.functor;
      if (equal) {
        const auto composite = kategoria::functors::compose(*r2.functor, *km.extension.functor);
        equal = composite.objects == r1.functor->objects && composite.arrows == r1.functor->arrows;
      }
      s.require("version 2's register after the map of kinds is version 1's register, as functors (Proposition 9.9)", equal);
    }
    s.require("what the revision changes is said by name",
              says(ad.changes, "Order becomes Poset") && says(ad.changes, "Semigroup is added") && says(ad.changes, "AbelianGroup is added") && says(ad.changes, "arbitrary becomes any") &&
                  says(ad.changes, "embeds is dropped") && says(ad.changes, "axis given_by is dropped") && says(ad.changes, "axis modular is added") && says(ad.changes, "quotient_of becomes image_of") &&
                  says(ad.changes, "subgroup_of is added"),
              std::to_string(ad.changes.size()) + " changes");
  }
  {
    Mapping moved = m;
    moved.kinds["FiniteGroup"] = "Group";
    const auto am = admit(o1, o2, moved, cond);
    s.require("a revision that moves a kind to another register is refused", !am.admitted() && am.verdict.reason.find("FiniteGroup (Finite) would become Group (Any)") != std::string::npos, am.verdict.reason);
    Mapping twisted = m;
    twisted.kinds["Lattice"] = "Group";
    const auto at = admit(o1, o2, twisted, cond);
    s.require("a revision whose map of kinds is no functor is refused by kategoria, at the arrow from Lattice to Order",
              !at.admitted() && at.checks.back().verdict.fails() && at.checks.back().verdict.piece("at") == "Lattice≤Order", at.checks.back().verdict.reason);
    Mapping reversed = m;
    reversed.values["class"] = {{"abelian", "any"}, {"nilpotent", "solvable"}, {"solvable", "nilpotent"}, {"arbitrary", "abelian"}};
    const auto ar = admit(o1, o2, reversed, cond);
    const Check* order = named(ar.checks, order_kept);
    s.require("a revision that reverses an ordered axis is refused by kategoria", !ar.admitted() && order && order->verdict.fails() && ar.verdict.reason.find("order") != std::string::npos, ar.verdict.reason);
    Mapping narrowed = m;
    narrowed.relations["acts_on"] = "subgroup_of";
    const auto an = admit(o1, o2, narrowed, cond);
    s.require("a revision whose relation's image does not contain it is refused", !an.admitted() && an.verdict.reason.find("acts_on (Group -> Structure) would become subgroup_of") != std::string::npos, an.verdict.reason);
  }
  {
    Conditions keep = cond;
    keep.fixed = {"Structure"};
    Conditions two = cond;
    two.fixed = {"Structure", "Magma"};
    Conditions renamed = cond;
    renamed.fixed = {"Structure", "Order"};
    const auto ak = admit(o1, o2, m, keep), a2 = admit(o1, o2, m, two), an = admit(o1, o2, m, renamed);
    s.require("kept fixed, the root is kept and every kind still reduces to it; so do the magmas; a fixed kind renamed away is refused (Proposition 9.13)",
              ak.admitted() && a2.admitted() && !an.admitted() && an.verdict.reason.find("the fixed kind Order is not in both versions") != std::string::npos, an.verdict.reason);
    const auto t1 = read("ontology t version 1\nregisters R\nkind Top in R\nkind A under Top\nkind Q under A\nkind B under A\n");
    const auto t2 = read("ontology t version 2\nregisters R\nkind Top in R\nkind A under Top\nkind Q under A\nkind B under Q\n");
    const auto id = read_mapping("revision t from 1 to 2\n");
    Conditions fixed;
    fixed.fixed = {"Top", "A", "Q"};
    const auto plain = admit(t1.ontology, t2.ontology, id.mapping), held = admit(t1.ontology, t2.ontology, id.mapping, fixed);
    s.require("a revision that moves a kind beneath another fixed kind is refused, although its map of kinds is a functor",
              plain.admitted() && !held.admitted() && held.verdict.reason.find("B reduces to A, and its image B to Q") != std::string::npos, held.verdict.reason);
  }

  // ---- Carrying ----
  {
    const auto mg = migrate(rec, o1, o2, m);
    const Fact* f2 = nullptr;
    for (const auto& x : mg.record.facts)
      if (x.id == "f2") f2 = &x;
    s.require("carried along the revision, the free group's class arbitrary is now any, and the quotients are images",
              f2 && f2->axes.at("class") == "any" && says(mg.kept, "class arbitrary is now any") && says(mg.kept, "z2 quotient_of z4 is now image_of") && mg.record.facts.size() == rec.facts.size());
    s.require("what the revision does not keep is said: how each structure was given, and the chain's embedding",
              says(mg.lost, "given_by = generators") && says(mg.lost, "given_by = formula") && says(mg.lost, "embeds") && mg.record.links.size() == 3);
    s.require("what the revision now requires and the record lacks is named: the class of the integers",
              mg.problems.size() == 1 && names(mg.problems, "class is required for CyclicGroup and not given"), mg.problems.empty() ? "none" : mg.problems[0].where + ": " + mg.problems[0].what);
    const auto kan = carried_as_extension(rec, o1, o2, m);
    s.require("carrying is the left Kan extension of the record along the map of kinds (Proposition 9.10)", kan.holds(), kan.reason);
  }
  {
    // A revision that merges monoids into magmas: version 2 of the structures without monoids, groups beneath magmas.
    Ontology merged = o1;
    merged.version = 2;
    std::erase_if(merged.kinds, [](const Kind& k) { return k.name == "Monoid"; });
    for (auto& k : merged.kinds)
      if (k.name == "Group") k.parent = "Magma";
    Mapping into = read_mapping("revision structures from 1 to 2\nmap kind Monoid -> Magma\n").mapping;
    const auto am = admit(o1, merged, into, cond);
    const auto kan = carried_as_extension(rec, o1, merged, into);
    s.require("where a revision merges two kinds, carrying is still the left Kan extension: the monoid of naturals is now a magma",
              am.admitted() && kan.holds() && says(migrate(rec, o1, merged, into).kept, "Monoid is now Magma"), am.admitted() ? kan.reason : am.verdict.reason);
  }
  {
    // Every one-fact record that fits version 1: each kind, with every value or none on each axis that applies.
    std::size_t fitting = 0, lacking = 0, clean = 0;
    for (const auto& k : o1.kinds) {
      std::vector<const Axis*> on;
      for (const auto& a : o1.axes)
        if (o1.applies(a, k.name)) on.push_back(&a);
      std::size_t combos = 1;
      for (const auto* a : on) combos *= a->values.size() + 1;
      for (std::size_t code = 0; code < combos; code++) {
        Fact f{"x", k.name, "", {}};
        std::size_t c = code;
        for (const auto* a : on) {
          const std::size_t pick = c % (a->values.size() + 1);
          c /= a->values.size() + 1;
          if (pick < a->values.size()) f.axes[a->name] = a->values[pick];
        }
        Record r;
        r.facts = {f};
        if (!problems(o1, r).empty()) continue;
        fitting++;
        const auto mg = migrate(r, o1, o2, m);
        bool only_required = mg.record.facts.size() == 1;
        for (const auto& p : mg.problems) only_required = only_required && p.what.find(" is required for ") != std::string::npos && p.what.find(" and not given") != std::string::npos;
        lacking += !mg.problems.empty();
        clean += only_required;
      }
    }
    std::size_t typed = 0, pairs = 0;
    for (const auto& rel : o1.relations) {
      const std::string img = image_relation(m, rel.name);
      if (img.empty()) continue;
      const Relation* nr = o2.relation(img);
      for (const auto& a : o1.kinds)
        for (const auto& b : o1.kinds) {
          if (!o1.beneath(a.name, rel.from) || !o1.beneath(b.name, rel.to)) continue;
          pairs++;
          typed += nr && o2.beneath(image_kind(m, a.name), nr->from) && o2.beneath(image_kind(m, b.name), nr->to);
        }
    }
    s.require("of the 96 one-fact records that fit version 1, every one is carried and lacks only what version 2 requires (the 8 groups without a class); every link of a kept relation stays typed (Proposition 9.11)",
              fitting == 96 && clean == 96 && lacking == 8 && typed == pairs && pairs > 0,
              std::to_string(fitting) + " fit, " + std::to_string(clean) + " clean, " + std::to_string(lacking) + " lacking, " + std::to_string(typed) + " of " + std::to_string(pairs) + " links typed");
  }
  {
    const Axis* a = o1.axis("class");
    const Axis* b = o2.axis("class");
    bool kept = a && b;
    for (std::size_t i = 0; kept && i < a->values.size(); i++)
      for (std::size_t j = i; j < a->values.size(); j++) kept = kept && rank(*b, image_value(m, "class", a->values[i])) <= rank(*b, image_value(m, "class", a->values[j]));
    s.require("on the ordered axis, every pair of values in order stays in order once carried (Proposition 9.12)", kept);
  }
  return s.done();
}
