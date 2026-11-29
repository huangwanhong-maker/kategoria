// Finite Grothendieck sites, presheaves, locality/gluing verification, obstruction witnesses, and exact abelian Čech H¹
// obstruction certificates.
//
// Mathematical basis (Mac Lane & Moerdijk 1992, Sheaves in Geometry and Logic, ch. III; Bott & Tu 1982, §10):
//   - A presheaf P : C^op → FinSet satisfies the sheaf condition for a covering family {u_i : U_i → U} iff for every
//     compatible family {s_i ∈ P(U_i)} (meaning P(p₁)(s_i) = P(p₂)(s_j) for every W with u_i ∘ p₁ = u_j ∘ p₂), there exists
//     a unique global section s ∈ P(U) with P(u_i)(s) = s_i for all i.
//   - For a finite cover nerve U = {U_0, …, U_{n-1}} and an abelian coefficient group A ∈ {ℤ, ℤ/m}, a 1-cochain c_{ij}
//     lies in im(δ⁰) (i.e. [c] = 0 ∈ H¹(U, A)) iff c satisfies the 1-cocycle condition on triple overlaps AND the signed
//     sum (holonomy) of c around every cycle in the 1-skeleton of the nerve vanishes in A.
//
// Invariant 5 (search and check apart): every global gluing, 0-cochain trivialisation, and obstruction cycle is checked
// independently against the defining equations before returning.

#pragma once

#include <kategoria/finite/category.hpp>
#include <kategoria/kernel/verdict.hpp>
#include <kategoria/sets/copresheaf.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <limits>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace kategoria::sheaves {

using finite::Category;
using finite::Index;
using finite::none;
using kernel::Verdict;

// ---- Sites and Presheaves -------------------------------------------------------------------------------------------------

struct CoveringFamily {
  std::string name;
  Index target = 0;            // covered object U ∈ Ob(C)
  std::vector<Index> arrows;   // arrows u_i : U_i → U in C
};

struct Site {
  std::string name;
  Category category;
  std::vector<CoveringFamily> covers;
};

// Contravariant functor P : C^op → FinSet.
// For arrow u : V → U in C, restrict[u] maps sections in P(U) to sections in P(V).
struct Presheaf {
  std::string name;
  std::vector<std::vector<std::string>> sections;  // sections[U]: names of local sections at U
  std::vector<sets::Function> restrict;            // restrict[u] : P(cod u) → P(dom u)

  std::size_t size(Index u) const { return sections[u].size(); }
  std::string label(Index u, Index s) const {
    return (u < sections.size() && s < sections[u].size()) ? sections[u][s] : ("#" + std::to_string(s));
  }
};

inline Verdict validate_site(const Site& site) {
  const std::string claim = (site.name.empty() ? site.category.name : site.name) + " is a valid finite site";
  if (auto v = finite::validate(site.category); !v.holds()) return v;
  const auto& C = site.category;
  std::size_t examined = 0;
  for (std::size_t k = 0; k < site.covers.size(); k++) {
    const auto& cov = site.covers[k];
    if (cov.target >= C.objects.size()) return Verdict::no(claim, "cover " + std::to_string(k) + " targets no object");
    for (Index u : cov.arrows) {
      examined++;
      if (u >= C.size()) return Verdict::no(claim, "cover " + std::to_string(k) + " names no arrow");
      if (C.cod(u) != cov.target) {
        return Verdict::no(claim, "arrow " + C.typed(u) + " does not land at covered object " + C.objects[cov.target], examined)
            .with("cover", cov.name.empty() ? std::to_string(k) : cov.name)
            .with("at", C.arrows[u].name);
      }
    }
  }
  return Verdict::yes(claim, kernel::count(site.covers.size(), "covering family") + " validated on " + C.name, examined);
}

// Convert a presheaf on C into a covariant Copresheaf on C^op for independent checking by kategoria::sets.
inline sets::Copresheaf as_copresheaf_on_op(const Category& C, const Presheaf& P) {
  sets::Copresheaf X;
  X.name = P.name;
  X.elements = P.sections;
  X.action = P.restrict;
  (void)C;
  return X;
}

inline Verdict verify_presheaf(const Category& C, const Presheaf& P) {
  const auto Cop = finite::opposite(C);
  const auto X = as_copresheaf_on_op(C, P);
  auto v = sets::verify(Cop, X);
  v.claim = (P.name.empty() ? "P" : P.name) + " is a presheaf " + C.name + "^op → FinSet";
  return v;
}

// ---- Gluing and Sheaf Verification ----------------------------------------------------------------------------------------

struct LocalFamily {
  std::size_t cover_index = 0;
  std::vector<Index> values;  // values[i] ∈ P(dom u_i)
};

struct GluingResult {
  Verdict verdict;
  std::string kind;                    // "glued", "overlap_mismatch", "gluing_obstruction", "ambiguous_gluing", "invalid"
  std::vector<Index> global_sections;  // all s ∈ P(U) restricting to values
};

// Check whether a specific local family on a covering family is overlap-compatible and glues uniquely.
inline GluingResult check_local_gluing(const Site& site, const Presheaf& P, const LocalFamily& fam) {
  const auto& C = site.category;
  if (fam.cover_index >= site.covers.size()) {
    return {Verdict::no("local gluing", "cover index out of range"), "invalid", {}};
  }
  const auto& cov = site.covers[fam.cover_index];
  const Index U = cov.target;
  const std::string cov_label = cov.name.empty() ? ("cover(" + C.objects[U] + ")") : cov.name;
  const std::string claim = "local family on " + cov_label + " glues uniquely in " + (P.name.empty() ? "P" : P.name);

  if (fam.values.size() != cov.arrows.size()) {
    return {Verdict::no(claim, "number of local sections does not match cover size"), "invalid", {}};
  }
  for (std::size_t i = 0; i < cov.arrows.size(); i++) {
    const Index Ui = C.dom(cov.arrows[i]);
    if (fam.values[i] >= P.size(Ui)) {
      return {Verdict::no(claim, "local section index out of range at " + C.objects[Ui]), "invalid", {}};
    }
  }

  // 1. Check compatibility on EVERY common refinement W --p1--> U_i, W --p2--> U_j with u_i ∘ p1 = u_j ∘ p2.
  std::size_t examined = 0;
  for (std::size_t i = 0; i < cov.arrows.size(); i++) {
    const Index ui = cov.arrows[i];
    const Index Ui = C.dom(ui);
    for (std::size_t j = i; j < cov.arrows.size(); j++) {
      const Index uj = cov.arrows[j];
      const Index Uj = C.dom(uj);
      for (Index W = 0; W < C.objects.size(); W++) {
        for (Index p1 : C.hom(W, Ui)) {
          const Index lhs = C.compose(ui, p1);
          for (Index p2 : C.hom(W, Uj)) {
            if (C.compose(uj, p2) != lhs) continue;
            examined++;
            const Index ri = P.restrict[p1][fam.values[i]];
            const Index rj = P.restrict[p2][fam.values[j]];
            if (ri != rj) {
              auto v = Verdict::no(claim,
                                   "local sections disagree on overlap " + C.objects[W] + " between " + C.objects[Ui] + " and " + C.objects[Uj] +
                                       ": " + P.label(W, ri) + " ≠ " + P.label(W, rj),
                                   examined)
                           .with("overlap", C.objects[W])
                           .with("patch_i", C.objects[Ui])
                           .with("patch_j", C.objects[Uj])
                           .with("left", P.label(W, ri))
                           .with("right", P.label(W, rj));
              return {std::move(v), "overlap_mismatch", {}};
            }
          }
        }
      }
    }
  }

  // 2. Find all global sections s ∈ P(U) whose restrictions match fam.values.
  std::vector<Index> globals;
  for (Index s = 0; s < P.size(U); s++) {
    examined++;
    bool matches = true;
    for (std::size_t i = 0; i < cov.arrows.size(); i++) {
      if (P.restrict[cov.arrows[i]][s] != fam.values[i]) {
        matches = false;
        break;
      }
    }
    if (matches) globals.push_back(s);
  }

  if (globals.empty()) {
    auto v = Verdict::no(claim, "local family is compatible on every overlap, yet admits no global section at " + C.objects[U], examined)
                 .with("cover", cov_label)
                 .with("target", C.objects[U]);
    return {std::move(v), "gluing_obstruction", {}};
  }
  if (globals.size() > 1) {
    auto v = Verdict::no(claim,
                         "locality fails at " + C.objects[U] + ": distinct global sections " + P.label(U, globals[0]) + " and " + P.label(U, globals[1]) +
                             " have identical restrictions on " + cov_label,
                         examined)
                 .with("cover", cov_label)
                 .with("global_1", P.label(U, globals[0]))
                 .with("global_2", P.label(U, globals[1]));
    return {std::move(v), "ambiguous_gluing", std::move(globals)};
  }

  // Independent re-check of the unique global section (Invariant 5).
  const Index g = globals[0];
  for (std::size_t i = 0; i < cov.arrows.size(); i++) {
    if (P.restrict[cov.arrows[i]][g] != fam.values[i]) {
      return {Verdict::no(claim, "internal check failed on glued section"), "invalid", {}};
    }
  }
  auto v = Verdict::yes(claim, "compatible on all overlaps and glues uniquely to " + P.label(U, g), examined)
               .with("global", P.label(U, g))
               .with("cover", cov_label);
  return {std::move(v), "glued", std::move(globals)};
}

// Decide whether presheaf P is a sheaf on the finite site (exhaustively checking locality and gluing over all covers).
inline Verdict verify_sheaf(const Site& site, const Presheaf& P, std::size_t family_limit = 100'000) {
  const std::string claim = (P.name.empty() ? "P" : P.name) + " is a sheaf on " + (site.name.empty() ? site.category.name : site.name);
  if (auto v = validate_site(site); !v.holds()) return v;
  if (auto v = verify_presheaf(site.category, P); !v.holds()) return v;

  const auto& C = site.category;
  std::size_t examined = 0;

  for (std::size_t k = 0; k < site.covers.size(); k++) {
    const auto& cov = site.covers[k];
    const Index U = cov.target;
    const std::string cov_label = cov.name.empty() ? ("cover(" + C.objects[U] + ")") : cov.name;

    // Step A: Direct locality (separation) check on all pairs of global sections in P(U).
    for (Index s1 = 0; s1 < P.size(U); s1++) {
      for (Index s2 = s1 + 1; s2 < P.size(U); s2++) {
        examined++;
        bool same = true;
        for (Index u : cov.arrows) {
          if (P.restrict[u][s1] != P.restrict[u][s2]) {
            same = false;
            break;
          }
        }
        if (same) {
          return Verdict::no(claim,
                             "locality fails on " + cov_label + ": " + P.label(U, s1) + " ≠ " + P.label(U, s2) + " agree on every patch",
                             examined)
              .with("cover", cov_label)
              .with("global_1", P.label(U, s1))
              .with("global_2", P.label(U, s2));
        }
      }
    }

    // Step B: Enumerate local families on cov (checking product size against family_limit per Invariant 6).
    std::size_t total_families = 1;
    for (Index u : cov.arrows) {
      const std::size_t sz = P.size(C.dom(u));
      if (sz == 0) {
        total_families = 0;
        break;
      }
      if (total_families > family_limit / sz) {
        return Verdict::unknown(claim, "local family space on " + cov_label + " exceeds bound " + std::to_string(family_limit), examined)
            .with("cover", cov_label);
      }
      total_families *= sz;
    }

    // Empty cover: a sheaf must send an object covered by the empty family to a singleton (terminal set).
    if (cov.arrows.empty()) {
      examined++;
      if (P.size(U) != 1) {
        return Verdict::no(claim, "empty cover on " + C.objects[U] + " requires |P(" + C.objects[U] + ")| = 1, got " + std::to_string(P.size(U)), examined)
            .with("cover", cov_label);
      }
      continue;
    }

    for (std::size_t code = 0; code < total_families; code++) {
      LocalFamily fam;
      fam.cover_index = k;
      fam.values.resize(cov.arrows.size());
      std::size_t rem = code;
      for (std::size_t i = 0; i < cov.arrows.size(); i++) {
        const std::size_t sz = P.size(C.dom(cov.arrows[i]));
        fam.values[i] = static_cast<Index>(rem % sz);
        rem /= sz;
      }
      const auto gr = check_local_gluing(site, P, fam);
      examined += gr.verdict.examined;
      if (gr.kind == "overlap_mismatch") continue;  // incompatible families impose no gluing obligation
      if (gr.kind != "glued") {
        auto v = Verdict::no(claim, "sheaf condition fails on " + cov_label + ": " + gr.verdict.reason, examined);
        for (const auto& ev : gr.verdict.evidence) v.with(ev.role, ev.value);
        return v;
      }
    }
  }

  return Verdict::yes(claim, "locality and unique gluing hold for all compatible families across " + kernel::count(site.covers.size(), "cover"), examined);
}

// ---- Exact Abelian Čech H⁰ and H¹ Obstructions (ℤ or ℤ/m coefficients) ----------------------------------------------------

struct CechCover {
  std::string name;
  std::vector<std::string> patches;             // U_0, …, U_{n-1}
  std::vector<std::pair<Index, Index>> overlaps;  // oriented edges (i, j) with i < j where U_i ∩ U_j ≠ ∅
};

struct CechCocycle1 {
  std::vector<std::int64_t> values;  // values[e] = c_{ij} on overlaps[e] = (i, j)
  std::int64_t modulus = 0;          // 0 for ℤ, m > 0 for ℤ/m
};

struct CechResult {
  Verdict verdict;
  bool is_cocycle = false;
  bool is_coboundary = false;
  std::size_t h0_rank = 0;                     // number of connected components of the cover nerve
  std::vector<std::int64_t> trivialization;    // 0-cochain g with g_j - g_i ≡ c_{ij} (when coboundary)
  std::vector<Index> obstruction_cycle;        // sequence of patch indices witnessing non-zero holonomy
  std::int64_t holonomy = 0;                   // non-zero cycle sum (when [c] ≠ 0 ∈ H¹)
};

namespace detail {

inline std::int64_t norm_coeff(std::int64_t v, std::int64_t mod) {
  if (mod <= 0) return v;
  const std::int64_t r = v % mod;
  return r < 0 ? r + mod : r;
}

inline bool safe_add(std::int64_t a, std::int64_t b, std::int64_t& out) {
  if ((b > 0 && a > std::numeric_limits<std::int64_t>::max() - b) ||
      (b < 0 && a < std::numeric_limits<std::int64_t>::min() - b)) {
    return false;
  }
  out = a + b;
  return true;
}

inline bool safe_sub(std::int64_t a, std::int64_t b, std::int64_t& out) {
  if ((b < 0 && a > std::numeric_limits<std::int64_t>::max() + b) ||
      (b > 0 && a < std::numeric_limits<std::int64_t>::min() + b)) {
    return false;
  }
  out = a - b;
  return true;
}

}  // namespace detail

// Check whether a 1-cochain c on a finite cover nerve is a valid 1-cocycle and whether its Čech cohomology class
// [c] ∈ H¹(U, A) vanishes (trivial coboundary) or defines a non-trivial gluing obstruction (non-zero holonomy cycle).
inline CechResult check_cech_h1(const CechCover& cover, const CechCocycle1& cocycle) {
  const std::string claim = "Čech class [c] ∈ H¹(" + (cover.name.empty() ? "U" : cover.name) + ", " +
                            (cocycle.modulus > 0 ? ("ℤ/" + std::to_string(cocycle.modulus)) : "ℤ") + ") vanishes";
  const std::size_t n = cover.patches.size();
  const std::size_t m = cover.overlaps.size();
  if (cocycle.modulus < 0) return {Verdict::no(claim, "modulus must be non-negative"), false, false, 0, {}, {}, 0};
  if (cocycle.values.size() != m) return {Verdict::no(claim, "1-cochain length does not match overlap count"), false, false, 0, {}, {}, 0};

  // Validate overlaps and build lookup map (i, j) -> (edge_index, c_{ij}).
  std::map<std::pair<Index, Index>, std::int64_t> edge_val;
  for (std::size_t e = 0; e < m; e++) {
    const auto [i, j] = cover.overlaps[e];
    if (i >= n || j >= n || i >= j) {
      return {Verdict::no(claim, "overlap " + std::to_string(e) + " must satisfy 0 ≤ i < j < n"), false, false, 0, {}, {}, 0};
    }
    if (edge_val.count({i, j})) {
      return {Verdict::no(claim, "duplicate overlap (" + cover.patches[i] + ", " + cover.patches[j] + ")"), false, false, 0, {}, {}, 0};
    }
    edge_val[{i, j}] = detail::norm_coeff(cocycle.values[e], cocycle.modulus);
  }

  // 1. Verify the 1-cocycle condition c_{ij} + c_{jk} - c_{ik} ≡ 0 on every triple (i < j < k) with all three overlaps.
  std::size_t examined = 0;
  for (Index i = 0; i < n; i++) {
    for (Index j = i + 1; j < n; j++) {
      auto it_ij = edge_val.find({i, j});
      if (it_ij == edge_val.end()) continue;
      for (Index k = j + 1; k < n; k++) {
        auto it_jk = edge_val.find({j, k});
        auto it_ik = edge_val.find({i, k});
        if (it_jk == edge_val.end() || it_ik == edge_val.end()) continue;
        examined++;
        std::int64_t sum = 0, defect = 0;
        if (!detail::safe_add(it_ij->second, it_jk->second, sum) || !detail::safe_sub(sum, it_ik->second, defect)) {
          return {Verdict::unknown(claim, "64-bit integer overflow while checking triple-overlap cocycle condition", examined), false, false, 0, {}, {}, 0};
        }
        defect = detail::norm_coeff(defect, cocycle.modulus);
        if (defect != 0) {
          auto v = Verdict::no(claim,
                               "not a 1-cocycle: triple (" + cover.patches[i] + ", " + cover.patches[j] + ", " + cover.patches[k] +
                                   ") has δ¹(c) = " + std::to_string(defect) + " ≠ 0",
                               examined)
                       .with("triple", cover.patches[i] + ", " + cover.patches[j] + ", " + cover.patches[k])
                       .with("defect", std::to_string(defect));
          return {std::move(v), false, false, 0, {}, {}, defect};
        }
      }
    }
  }

  // 2. Build undirected adjacency with signed edge weights w(u -> v) = c_{uv} if u < v else -c_{vu}.
  struct Adj {
    Index to;
    std::int64_t weight;
  };
  std::vector<std::vector<Adj>> adj(n);
  for (const auto& [uv, val] : edge_val) {
    const Index u = uv.first, v = uv.second;
    adj[u].push_back({v, detail::norm_coeff(val, cocycle.modulus)});
    adj[v].push_back({u, detail::norm_coeff(-val, cocycle.modulus)});
  }

  // BFS spanning forest integrating 0-cochain g_v = g_u + w(u -> v).
  std::vector<char> visited(n, 0);
  std::vector<std::int64_t> g(n, 0);
  std::vector<Index> parent(n, none);
  std::vector<std::size_t> depth(n, 0);
  std::size_t components = 0;

  for (Index root = 0; root < n; root++) {
    if (visited[root]) continue;
    components++;
    visited[root] = 1;
    g[root] = 0;
    parent[root] = none;
    depth[root] = 0;
    std::deque<Index> q;
    q.push_back(root);

    while (!q.empty()) {
      const Index u = q.front();
      q.pop_front();
      for (const auto& e : adj[u]) {
        examined++;
        if (!visited[e.to]) {
          std::int64_t next_g = 0;
          if (!detail::safe_add(g[u], e.weight, next_g)) {
            return {Verdict::unknown(claim, "64-bit integer overflow while integrating 0-cochain", examined), true, false, components, {}, {}, 0};
          }
          visited[e.to] = 1;
          g[e.to] = detail::norm_coeff(next_g, cocycle.modulus);
          parent[e.to] = u;
          depth[e.to] = depth[u] + 1;
          q.push_back(e.to);
        } else {
          // Check cycle holonomy along non-tree edge u -> e.to.
          std::int64_t expected = 0, hol = 0;
          if (!detail::safe_add(g[u], e.weight, expected) || !detail::safe_sub(expected, g[e.to], hol)) {
            return {Verdict::unknown(claim, "64-bit integer overflow while computing cycle holonomy", examined), true, false, components, {}, {}, 0};
          }
          hol = detail::norm_coeff(hol, cocycle.modulus);
          if (hol != 0) {
            // Reconstruct the exact closed cycle from LCA(u, e.to) through u -> e.to and back to LCA.
            std::vector<Index> left_path, right_path;
            Index a = u, b = e.to;
            while (depth[a] > depth[b]) { left_path.push_back(a); a = parent[a]; }
            while (depth[b] > depth[a]) { right_path.push_back(b); b = parent[b]; }
            while (a != b) {
              left_path.push_back(a); a = parent[a];
              right_path.push_back(b); b = parent[b];
            }
            const Index lca = a;
            std::vector<Index> cycle;
            cycle.push_back(lca);
            for (auto it = left_path.rbegin(); it != left_path.rend(); ++it) cycle.push_back(*it);
            for (Index node : right_path) cycle.push_back(node);
            cycle.push_back(lca);

            // Independently re-sum signed cocycle around the extracted cycle (Invariant 5).
            std::int64_t check_hol = 0;
            for (std::size_t t = 0; t + 1 < cycle.size(); t++) {
              const Index x = cycle[t], y = cycle[t + 1];
              const std::int64_t step = x < y ? edge_val.at({x, y}) : -edge_val.at({y, x});
              if (!detail::safe_add(check_hol, step, check_hol)) {
                return {Verdict::unknown(claim, "64-bit integer overflow checking cycle holonomy", examined), true, false, components, {}, {}, 0};
              }
            }
            check_hol = detail::norm_coeff(check_hol, cocycle.modulus);

            std::string cycle_str;
            for (std::size_t t = 0; t < cycle.size(); t++) {
              if (t) cycle_str += " → ";
              cycle_str += cover.patches[cycle[t]];
            }
            auto v = Verdict::no(claim,
                                 "non-trivial Čech H¹ obstruction: cycle " + cycle_str + " has holonomy " + std::to_string(check_hol) + " ≠ 0",
                                 examined)
                         .with("cycle", cycle_str)
                         .with("holonomy", std::to_string(check_hol));
            return {std::move(v), true, false, components, {}, std::move(cycle), check_hol};
          }
        }
      }
    }
  }

  // 3. Independent verification of g_j - g_i ≡ c_{ij} on every overlap (Invariant 5).
  for (const auto& [uv, val] : edge_val) {
    std::int64_t diff = 0;
    if (!detail::safe_sub(g[uv.second], g[uv.first], diff)) {
      return {Verdict::unknown(claim, "64-bit integer overflow verifying coboundary", examined), true, false, components, {}, {}, 0};
    }
    if (detail::norm_coeff(diff, cocycle.modulus) != detail::norm_coeff(val, cocycle.modulus)) {
      return {Verdict::no(claim, "internal coboundary check failed"), true, false, components, {}, {}, 0};
    }
  }

  auto v = Verdict::yes(claim,
                        "1-cocycle is a coboundary (trivial in H¹); verified 0-cochain across " + kernel::count(m, "overlap"),
                        examined)
               .with("h0_rank", std::to_string(components));
  return {std::move(v), true, true, components, std::move(g), {}, 0};
}

}  // namespace kategoria::sheaves
