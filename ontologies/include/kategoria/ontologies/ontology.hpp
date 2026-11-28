// Ontologies: taxonomies declared as data, and the language in which they and their revisions are written (decision 0005).
//
// A fixed taxonomy serves one use until the next needs another kind, another axis or another relation. Here a taxonomy is a
// script: it is read, printed back, admitted when its constraints hold and kategoria answers its categorical claims
// (admission.hpp), records are held to it (records.hpp), and a revision is admitted with a mapping from the old to the new,
// along which records are carried, what does not survive the carrying said by name (revision.hpp). The theory is in
// docs/theory.md §9.
//
//   registers      a chain of levels, lowest first; what a level means is the user's (the order of aboutness of a framework,
//                  a scale of size, the forces of acts);
//   kinds          a forest of kinds, each a kind of its parent, each in a register (inherited unless stated); a kind's
//                  register lies at or below its parent's, so that the register of a kind is a functor of the two orders;
//   axes           ways a member of a kind is described: nominal (a set of values) or ordered (values in a chain); an axis
//                  applies to some kinds and everything beneath them, and may be required for some of them;
//   relations      typed by the kinds of their ends: a link between two members names a relation whose ends contain the
//                  members' kinds.
//
// The language, one statement a line, '#' a comment, read by morphe's BNF:
//
//   ontology <Name> version <Integer>
//   registers <R> < <R> < ...
//   kind <Name> [under <Parent>] [in <Register>]
//   axis <name> : <value>, <value>, ...                 nominal
//   ordered axis <name> : <value> < <value> < ...       ordered, lowest first
//   applies <axis> to <Kind>, <Kind>, ...
//   requires <axis> for <Kind>, <Kind>, ...
//   relation <name> : <Kind> -> <Kind>
//
// A revision is a second ontology and a mapping, written:
//
//   revision <Name> from <Integer> to <Integer>
//   map kind <Old> -> <New>
//   map value <axis> <old> -> <new>
//   map relation <old> -> <new>
//   drop relation <old>
//
// Names that are the same in both need no mapping. A version that does not fit in 64 bits is refused, never wrapped.
//
// The language and its admission were first written in kybernesis's `ontology` (its decision 0005) for an ontology of facts,
// and moved here, general, so that any library standing on kategoria may declare a taxonomy as data (kybernesis's decision
// 0007).
#pragma once

#include <kategoria/kernel/verdict.hpp>

#include <morphe/formal/bnf.hpp>

#include <charconv>
#include <cstddef>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace kategoria::ontologies {

using kernel::Verdict;

struct Kind {
  std::string name, parent, register_;  // parent empty for a root; register empty when inherited
  bool operator==(const Kind&) const = default;
};

struct Axis {
  std::string name;
  bool ordered = false;
  std::vector<std::string> values;      // lowest first when ordered
  std::vector<std::string> applies;     // kinds it applies to, with everything beneath them
  std::vector<std::string> requires_;   // kinds for which it is required, with everything beneath them
  bool operator==(const Axis&) const = default;
};

struct Relation {
  std::string name, from, to;
  bool operator==(const Relation&) const = default;
};

struct Ontology {
  std::string name;
  long version = 0;
  std::vector<std::string> registers;  // lowest first
  std::vector<Kind> kinds;
  std::vector<Axis> axes;
  std::vector<Relation> relations;
  bool operator==(const Ontology&) const = default;

  const Kind* kind(const std::string& n) const {
    for (const auto& k : kinds)
      if (k.name == n) return &k;
    return nullptr;
  }
  const Axis* axis(const std::string& n) const {
    for (const auto& a : axes)
      if (a.name == n) return &a;
    return nullptr;
  }
  const Relation* relation(const std::string& n) const {
    for (const auto& r : relations)
      if (r.name == n) return &r;
    return nullptr;
  }
  // A kind's register, inherited along its parents; empty when none is declared on the way or the parents form a cycle.
  std::string register_of(const std::string& n) const {
    std::string at = n;
    for (std::size_t steps = 0; steps <= kinds.size(); steps++) {
      const Kind* k = kind(at);
      if (!k) return {};
      if (!k->register_.empty()) return k->register_;
      if (k->parent.empty()) return {};
      at = k->parent;
    }
    return {};
  }
  long register_index(const std::string& r) const {
    for (std::size_t i = 0; i < registers.size(); i++)
      if (registers[i] == r) return static_cast<long>(i);
    return -1;
  }
  // Whether a kind is the other or beneath it.
  bool beneath(const std::string& n, const std::string& ancestor) const {
    std::string at = n;
    for (std::size_t steps = 0; steps <= kinds.size(); steps++) {
      if (at == ancestor) return true;
      const Kind* k = kind(at);
      if (!k || k->parent.empty()) return false;
      at = k->parent;
    }
    return false;
  }
  bool applies(const Axis& a, const std::string& k) const {
    for (const auto& x : a.applies)
      if (beneath(k, x)) return true;
    return false;
  }
  bool required(const Axis& a, const std::string& k) const {
    for (const auto& x : a.requires_)
      if (beneath(k, x)) return true;
    return false;
  }
  // The kinds that are a kind of no other, in the order declared.
  std::vector<std::string> roots() const {
    std::vector<std::string> out;
    for (const auto& k : kinds)
      if (k.parent.empty()) out.push_back(k.name);
    return out;
  }
  // The least of these kinds at or above a kind, or empty when none is (the fixed kind it reduces to, revision.hpp).
  std::string reduces_to(const std::string& n, const std::vector<std::string>& among) const {
    std::string at = n;
    for (std::size_t steps = 0; steps <= kinds.size(); steps++) {
      for (const auto& f : among)
        if (f == at) return at;
      const Kind* k = kind(at);
      if (!k || k->parent.empty()) return {};
      at = k->parent;
    }
    return {};
  }
};

// A mapping from one version of an ontology to a later one: every name not written is its own image.
struct Mapping {
  std::string name;
  long from = 0, to = 0;
  std::map<std::string, std::string> kinds;                           // old -> new, where the name changes
  std::map<std::string, std::map<std::string, std::string>> values;  // axis -> old -> new
  std::map<std::string, std::string> relations;                       // old -> new
  std::set<std::string> dropped;                                      // relations dropped
  bool operator==(const Mapping&) const = default;
};

struct Fault {
  std::size_t line = 0;
  std::string message;
};

// ---- The language ---------------------------------------------------------------------------------------------------------------

namespace detail {

inline std::string_view grammar_text() {
  return R"bnf(
statement ::= header | registers | kind | axis | oaxis | applies | requires | relation | revision | mapkind | mapvalue | maprel | droprel ;
header    ::= "ontology" _sp oname _sp "version" _sp over ;
oname     ::= _name ;
over      ::= [0-9]+ ;
registers ::= "registers" _sp rname ( _s "<" _s rname )* ;
rname     ::= _name ;
kind      ::= "kind" _sp kname ( _sp "under" _sp kparent )? ( _sp "in" _sp regname )? ;
kname     ::= _name ;
kparent   ::= _name ;
regname   ::= _name ;
axis      ::= "axis" _sp xname _s ":" _s value ( _s "," _s value )* ;
oaxis     ::= "ordered" _sp "axis" _sp xname _s ":" _s value ( _s "<" _s value )* ;
xname     ::= _name ;
value     ::= _name ;
applies   ::= "applies" _sp xname _sp "to" _sp kref ( _s "," _s kref )* ;
requires  ::= "requires" _sp xname _sp "for" _sp kref ( _s "," _s kref )* ;
kref      ::= _name ;
relation  ::= "relation" _sp lname _s ":" _s lfrom _s "->" _s lto ;
lname     ::= _name ;
lfrom     ::= _name ;
lto       ::= _name ;
revision  ::= "revision" _sp oname _sp "from" _sp vfrom _sp "to" _sp vto ;
vfrom     ::= [0-9]+ ;
vto       ::= [0-9]+ ;
mapkind   ::= "map" _sp "kind" _sp old _s "->" _s new ;
mapvalue  ::= "map" _sp "value" _sp xname _sp old _s "->" _s new ;
maprel    ::= "map" _sp "relation" _sp old _s "->" _s new ;
droprel   ::= "drop" _sp "relation" _sp old ;
old       ::= _name ;
new       ::= _name ;
_name     ::= [A-Za-z_] [A-Za-z0-9_]* ;
_sp       ::= [ \t]+ ;
_s        ::= [ \t]* ;
)bnf";
}

inline const morphe::formal::Bnf& grammar() {
  static const morphe::formal::Bnf bnf = morphe::formal::compile_bnf(grammar_text());
  return bnf;
}

struct Line {
  std::string text;
  std::size_t number;
};

inline std::vector<Line> lines_of(std::string_view script) {
  std::vector<Line> out;
  std::string cur;
  std::size_t n = 1;
  auto flush = [&] {
    std::string l = cur;
    if (const auto h = l.find('#'); h != std::string::npos) l.erase(h);
    const auto a = l.find_first_not_of(" \t"), b = l.find_last_not_of(" \t");
    if (a != std::string::npos) out.push_back({l.substr(a, b - a + 1), n});
    cur.clear();
  };
  for (char c : script) {
    if (c == '\r') continue;
    if (c == '\n') {
      flush();
      n++;
    } else {
      cur += c;
    }
  }
  flush();
  return out;
}

template <class F>
inline void each_statement(std::string_view script, std::vector<Fault>& faults, F f) {
  for (const auto& l : lines_of(script)) {
    const auto parsed = grammar().parse(l.text);
    if (!parsed.accepted) {
      faults.push_back({l.number, parsed.error});
      continue;
    }
    const morphe::formal::ParseNode& top = parsed.tree;
    f(top.children.empty() ? top : top.children.front(), l.number);
  }
}

inline std::string text_of(const morphe::formal::ParseNode& n, const char* child) {
  const auto* c = n.child(child);
  return c ? c->text : std::string();
}

// A version number, refused with a fault when it does not fit in 64 bits.
inline long version_of(const std::string& digits, std::size_t line, std::vector<Fault>& faults) {
  long v = 0;
  const auto [end, error] = std::from_chars(digits.data(), digits.data() + digits.size(), v);
  if (error != std::errc() || end != digits.data() + digits.size()) {
    faults.push_back({line, "the version " + digits + " does not fit in 64 bits"});
    return 0;
  }
  return v;
}

}  // namespace detail

struct Reading {
  Ontology ontology;
  std::vector<Fault> faults;  // syntax only
  bool ok() const { return faults.empty(); }
};

// Reads an ontology. Every statement is parsed; a wrong one is reported with its line and what could have come next.
inline Reading read(std::string_view script) {
  Reading r;
  Ontology& o = r.ontology;
  bool header = false;
  detail::each_statement(script, r.faults, [&](const morphe::formal::ParseNode& n, std::size_t line) {
    const std::string& what = n.name;
    auto text = [&](const char* c) { return detail::text_of(n, c); };
    if (what == "header") {
      if (header) r.faults.push_back({line, "a second ontology statement"});
      header = true;
      o.name = text("oname"), o.version = detail::version_of(text("over"), line, r.faults);
    } else if (what == "registers") {
      if (!o.registers.empty()) r.faults.push_back({line, "a second registers statement"});
      for (const auto* x : n.all("rname")) o.registers.push_back(x->text);
    } else if (what == "kind") {
      o.kinds.push_back({text("kname"), text("kparent"), text("regname")});
    } else if (what == "axis" || what == "oaxis") {
      Axis a;
      a.name = text("xname"), a.ordered = what == "oaxis";
      for (const auto* x : n.all("value")) a.values.push_back(x->text);
      o.axes.push_back(std::move(a));
    } else if (what == "applies" || what == "requires") {
      Axis* a = nullptr;
      for (auto& x : o.axes)
        if (x.name == text("xname")) a = &x;
      if (!a) {
        r.faults.push_back({line, "the axis " + text("xname") + " is used before it is declared"});
        return;
      }
      for (const auto* x : n.all("kref")) (what == "applies" ? a->applies : a->requires_).push_back(x->text);
    } else if (what == "relation") {
      o.relations.push_back({text("lname"), text("lfrom"), text("lto")});
    } else {
      r.faults.push_back({line, "a statement of a revision in an ontology: " + what});
    }
  });
  if (!header && r.faults.empty()) r.faults.push_back({1, "no ontology statement (ontology <Name> version <Integer>)"});
  return r;
}

// Prints an ontology as a script that reads back to it.
inline std::string print(const Ontology& o) {
  std::string s = "ontology " + o.name + " version " + std::to_string(o.version) + "\n";
  if (!o.registers.empty()) {
    s += "registers";
    for (std::size_t i = 0; i < o.registers.size(); i++) s += (i ? " < " : " ") + o.registers[i];
    s += "\n";
  }
  for (const auto& k : o.kinds) s += "kind " + k.name + (k.parent.empty() ? "" : " under " + k.parent) + (k.register_.empty() ? "" : " in " + k.register_) + "\n";
  for (const auto& a : o.axes) {
    s += std::string(a.ordered ? "ordered axis " : "axis ") + a.name + " :";
    for (std::size_t i = 0; i < a.values.size(); i++) s += (i ? (a.ordered ? " < " : ", ") : " ") + a.values[i];
    s += "\n";
  }
  for (const auto& a : o.axes) {
    if (!a.applies.empty()) {
      s += "applies " + a.name + " to";
      for (std::size_t i = 0; i < a.applies.size(); i++) s += (i ? ", " : " ") + a.applies[i];
      s += "\n";
    }
    if (!a.requires_.empty()) {
      s += "requires " + a.name + " for";
      for (std::size_t i = 0; i < a.requires_.size(); i++) s += (i ? ", " : " ") + a.requires_[i];
      s += "\n";
    }
  }
  for (const auto& r : o.relations) s += "relation " + r.name + " : " + r.from + " -> " + r.to + "\n";
  return s;
}

struct MappingReading {
  Mapping mapping;
  std::vector<Fault> faults;
  bool ok() const { return faults.empty(); }
};

// Reads a mapping.
inline MappingReading read_mapping(std::string_view script) {
  MappingReading r;
  Mapping& m = r.mapping;
  bool header = false;
  detail::each_statement(script, r.faults, [&](const morphe::formal::ParseNode& n, std::size_t line) {
    auto text = [&](const char* c) { return detail::text_of(n, c); };
    if (n.name == "revision") {
      if (header) r.faults.push_back({line, "a second revision statement"});
      header = true;
      m.name = text("oname"), m.from = detail::version_of(text("vfrom"), line, r.faults), m.to = detail::version_of(text("vto"), line, r.faults);
    } else if (n.name == "mapkind") {
      m.kinds[text("old")] = text("new");
    } else if (n.name == "mapvalue") {
      m.values[text("xname")][text("old")] = text("new");
    } else if (n.name == "maprel") {
      m.relations[text("old")] = text("new");
    } else if (n.name == "droprel") {
      m.dropped.insert(text("old"));
    } else {
      r.faults.push_back({line, "a statement of an ontology in a revision: " + n.name});
    }
  });
  if (!header && r.faults.empty()) r.faults.push_back({1, "no revision statement (revision <Name> from <Integer> to <Integer>)"});
  return r;
}

// Prints a mapping as a script that reads back to it.
inline std::string print_mapping(const Mapping& m) {
  std::string s = "revision " + m.name + " from " + std::to_string(m.from) + " to " + std::to_string(m.to) + "\n";
  for (const auto& [o, n] : m.kinds) s += "map kind " + o + " -> " + n + "\n";
  for (const auto& [axis, vals] : m.values)
    for (const auto& [o, n] : vals) s += "map value " + axis + " " + o + " -> " + n + "\n";
  for (const auto& [o, n] : m.relations) s += "map relation " + o + " -> " + n + "\n";
  for (const auto& r : m.dropped) s += "drop relation " + r + "\n";
  return s;
}

}  // namespace kategoria::ontologies
