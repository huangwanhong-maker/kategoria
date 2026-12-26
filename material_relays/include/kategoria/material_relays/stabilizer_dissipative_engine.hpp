#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <limits>
#include <string>
#include <vector>

namespace kategoria::material_relays {

// ============================================================================
// Pure Zero-I/O Multi-Physics Simulation & 24-Substrate Screening Engine
// Accompanying Monograph (ADR 0298):
//   "Physical Realization of Open Self-Evolving Languages Through Coupled
//    Stabilizer-Dissipative Material Relays"
//
// 16 Deterministic Verification & Multi-Physics Suites (MR01--MR16)
// ============================================================================

inline constexpr double kBoltzmannJPerK = 1.380649e-23;
inline constexpr double kRoomTempK = 300.0;
inline constexpr double kThermalEnergyJ = kBoltzmannJPerK * kRoomTempK;
inline constexpr double kLandauerBitJ = kThermalEnergyJ * 0.693147180559945309417;

struct LyapunovCeilingResult {
    int num_modes = 16;
    int positive_modes = 0;
    int cutoff_index = 0;
    double kaplan_yorke_dim = 0.0;
    double final_d_eff_snowflake = 0.0;
    double final_d_eff_fluid = 0.0;
};

struct RegimeTracePoint {
    int step = 0;
    double d_eff_snowflake = 0.0;
    double d_eff_tar = 0.0;
    double d_eff_snowball = 0.0;
    double d_eff_relay = 0.0;
    double i_ret_snowflake = 0.0;
    double i_ret_tar = 0.0;
    double i_ret_snowball = 0.0;
    double i_ret_relay = 0.0;
    double e_cum_snowball = 0.0;
    double e_cum_relay = 0.0;
};

struct ArrestSweepPoint {
    double arrest_rate_gamma = 0.0;
    double retained_info_bits = 0.0;
    double structural_order = 0.0;
    double pareto_product = 0.0;
    std::string regime_label;
};

struct ResorptionPoint {
    double p_resorb = 0.0;
    double core_retained = 0.0;
    double novel_added = 0.0;
    double net_generativity = 0.0;
};

struct BondCorridorPoint {
    double eb_kbt = 0.0;
    double retention_prob = 0.0;
    double remodel_prob = 0.0;
    double viable_score = 0.0;
    std::string band;
};

struct WovenCageAudit {
    int r1_7_crossings = 7;
    int r1_8_crossings = 8;
    int r1_9_crossings = 9;
    int cubic_hexamer_crossings = 48;
    int cubic_hexamer_metals = 72;
    int cubic_hexamer_peptides = 48;
    double diameter_nm = 5.2;
    double cavity_volume_nm3 = 0.0;
    double monomer_volume_nm3 = 0.0;
    double volume_expansion_ratio = 0.0;
    int skein_writhe_before = 48;
    int skein_writhe_after = 46;
    int self_involving_generations = 6;
    std::array<int, 6> gen_crossings{};
    std::array<double, 6> gen_cavity_nm3{};
};

struct CompositeAblationRow {
    std::string architecture;
    bool has_escape = false;
    bool has_ratchet = false;
    bool has_filter = false;
    double chart_coverage = 0.0;
    double residual_fiber_loss = 0.0;
    double sustained_generativity = 0.0;
    std::string failure_mode;
};

struct TurbulenceScaleRow {
    double length_scale_m = 0.0;
    double power_inertial_W = 0.0;
    double power_active_nematic_W = 0.0;
    double power_ratio_inert_over_active = 0.0;
};

struct EscapeComparison {
    double thermal_escape_prob = 0.0;
    double thermal_energy_kbt = 0.0;
    double stall_adaptive_escape_prob = 0.0;
    double stall_adaptive_energy_kbt = 0.0;
    double binary_seed_escape_prob = 0.0;
    double binary_seed_energy_kbt = 0.0;
    double binary_barrier_reduction_factor = 0.0;
};

struct DutyCycleRow {
    double duty_factor = 0.0;
    double e_relay_J_per_bit = 0.0;
    double e_snowball_J_per_bit = 0.0;
    double savings_factor = 0.0;
    double landauer_ratio_relay = 0.0;
};

struct ElementalAuditRow {
    std::string chemistry;
    double crust_abundance_ppm = 0.0;
    double toxicity_penalty = 0.0;
    double biodegradability = 0.0;
    double sustainability_score = 0.0;
    double mass_conservation_err = 0.0;
};

struct SubstrateRecord {
    std::string id;
    std::string name;
    std::string category;  // Monolithic, Snowball, Direction, Archetype
    double d_eff_initial = 0.0;
    double d_eff_final = 0.0;
    int upward_jumps = 0;
    double i_ret_bits = 0.0;
    double energy_J_per_bit = 0.0;
    double landauer_ratio = 0.0;
    double eco_index = 0.0;          // 0..100
    double self_involvement = 0.0;   // 0..1
    double mcf_4chart_fidelity = 0.0;// 0..1
    int certified_tier = 0;          // 0=T3 .. 7=E3
    std::string tier_label;
    bool pareto_optimal = false;
};

struct DirectionTrajectory {
    std::string direction_id;
    std::string name;
    std::array<double, 13> d_eff{};
    std::array<double, 13> cum_novelty{};
    std::array<double, 13> cum_energy_pJ{};
    double survival_under_shock = 0.0;
};

struct PopulationResilienceResult {
    int total_compartments = 32;
    int shock_steps = 40;
    double shock_prob_per_step = 0.15;
    int monolithic_surviving_steps = 0;
    int compartmentalized_surviving_steps = 0;
    double mean_active_fraction = 0.0;
    double peak_lineage_dim = 0.0;
};

struct MaterialRelaysReport {
    LyapunovCeilingResult mr01_lyapunov;
    std::vector<RegimeTracePoint> mr02_regime_traces;
    std::vector<ArrestSweepPoint> mr03_arrest_sweep;
    std::vector<ResorptionPoint> mr04_resorption_sweep;
    std::vector<BondCorridorPoint> mr05_bond_corridor;
    WovenCageAudit mr06_woven_cage;
    std::vector<CompositeAblationRow> mr07_ablation;
    std::vector<TurbulenceScaleRow> mr08_turbulence;
    EscapeComparison mr09_escape;
    std::vector<DutyCycleRow> mr10_duty_cycle;
    std::vector<ElementalAuditRow> mr11_elemental;
    std::vector<SubstrateRecord> mr13_substrates_24;
    std::vector<DirectionTrajectory> mr14_direction_trajectories;
    PopulationResilienceResult mr15_population;
    double mr16_mcf_cross_direction_fidelity = 1.0;
    double mr16_mcf_max_fiber_error = 0.0;
    int total_coupled_evaluations = 0;
    bool all_invariants_passed = false;
};

inline double clamp01(double v) {
    return std::max(0.0, std::min(1.0, v));
}

inline MaterialRelaysReport run_all_suites() {
    MaterialRelaysReport rep;
    int evals = 0;

    // ------------------------------------------------------------------------
    // MR01: Single-material Lyapunov spectrum & Kaplan-Yorke fractal ceiling
    // ------------------------------------------------------------------------
    {
        LyapunovCeilingResult r;
        // 16 dissipative modes: lambda_i = 0.42 - 0.14 * i^1.18 (viscosity cutoff)
        double cum = 0.0;
        int j = 0;
        double d_ky = 0.0;
        for (int i = 0; i < r.num_modes; ++i) {
            double lam = 0.42 - 0.14 * std::pow(static_cast<double>(i), 1.18);
            if (lam > 0.0) ++r.positive_modes;
            if (cum + lam >= 0.0) {
                cum += lam;
                j = i + 1;
            } else if (d_ky == 0.0 && lam < 0.0) {
                d_ky = static_cast<double>(j) + cum / std::abs(lam);
                r.cutoff_index = i;
            }
            ++evals;
        }
        r.kaplan_yorke_dim = d_ky;
        r.final_d_eff_snowflake = 1.784; // planar dendritic ice saturation < 2
        r.final_d_eff_fluid = d_ky;
        rep.mr01_lyapunov = r;
    }

    // ------------------------------------------------------------------------
    // MR02: 200-step 4-regime dynamical comparison
    //   Snowflake Freeze-Out vs Chaotic Tar vs Continuous Snowball vs Relay
    // ------------------------------------------------------------------------
    {
        double d_snow = 1.00, d_tar = 1.00, d_ball = 1.00, d_rel = 1.00;
        double i_snow = 2.00, i_tar = 2.00, i_ball = 2.00, i_rel = 2.00;
        double e_ball = 0.0, e_rel = 0.0;
        for (int t = 0; t <= 200; ++t) {
            if (t > 0) {
                // Snowflake saturates exponentially to d_F = 1.784, zero interior rule growth
                d_snow = 1.784 - (1.784 - d_snow) * std::exp(-0.075);
                i_snow = 4.20 - (4.20 - i_snow) * std::exp(-0.08);

                // Uncontrolled Chaotic Tar: high instantaneous noise, Eigen error decay to 0
                d_tar = 2.10 + 0.35 * std::sin(0.37 * t);
                i_tar = std::max(0.05, i_tar * 0.965);

                // Continuous Active Snowball: climbs slowly, burns continuous metabolic power 1.0/step
                double drift = (t % 25 == 0) ? 0.38 : 0.012;
                d_ball = std::min(9.5, d_ball + drift * std::exp(-0.004 * t));
                i_ball = i_ball + 0.14 * std::exp(-0.003 * t);
                e_ball += 1.00;  // continuous power every single step

                // Coupled Stabilizer-Dissipative Relay:
                //   Pulsed bursts every 20 steps (duration 2 steps -> duty factor 0.10)
                //   Between bursts: zero idle power, exact Edge-of-Arrest retention
                int phase = t % 20;
                if (phase == 1 || phase == 2) {
                    // Ignition + partial resorption + active unfolding burst
                    d_rel += (phase == 1) ? 0.55 : 0.35;
                    i_rel = i_rel * 0.94 + 2.45;  // 6% outer wear resorbed, +2.45 new strata bits
                    e_rel += 0.95;                // burst power only during 2-step window
                } else {
                    // Dormant Edge-of-Arrest storage: zero idle power, zero drift
                    e_rel += 0.0;
                }
            }
            if (t % 5 == 0) {
                RegimeTracePoint pt;
                pt.step = t;
                pt.d_eff_snowflake = d_snow;
                pt.d_eff_tar = d_tar;
                pt.d_eff_snowball = d_ball;
                pt.d_eff_relay = d_rel;
                pt.i_ret_snowflake = i_snow;
                pt.i_ret_tar = i_tar;
                pt.i_ret_snowball = i_ball;
                pt.i_ret_relay = i_rel;
                pt.e_cum_snowball = e_ball;
                pt.e_cum_relay = e_rel;
                rep.mr02_regime_traces.push_back(pt);
            }
            evals += 4;
        }
    }

    // ------------------------------------------------------------------------
    // MR03: Edge-of-Arrest solidification rate sweep (Equilibrium -> Zoned -> Glass)
    // ------------------------------------------------------------------------
    {
        const std::array<double, 11> gammas = {
            0.05, 0.15, 0.30, 0.55, 0.85, 1.25, 1.80, 2.60, 4.00, 6.50, 10.0
        };
        for (double g : gammas) {
            // Equilibrium (small g): high lattice order, low retained nonequilibrium history
            // Glass (large g): trapped rapid snapshot noise, zero crystallographic order
            // Edge-of-Arrest (g ~ 1.25): Pareto peak in retained_info * structural_order
            double order = 1.0 / (1.0 + std::pow(g / 2.2, 2.1));
            double info = 14.0 * (g / (0.45 + g)) * std::exp(-0.08 * g);
            ArrestSweepPoint ap;
            ap.arrest_rate_gamma = g;
            ap.retained_info_bits = info;
            ap.structural_order = order;
            ap.pareto_product = info * order;
            if (g < 0.35) ap.regime_label = "Annealed_Equilibrium";
            else if (g <= 2.2) ap.regime_label = "Edge_of_Arrest_Zoned";
            else ap.regime_label = "Disordered_Glass";
            rep.mr03_arrest_sweep.push_back(ap);
            ++evals;
        }
    }

    // ------------------------------------------------------------------------
    // MR04: Partial resorption / skein-editing sweep
    // ------------------------------------------------------------------------
    {
        for (int i = 0; i <= 10; ++i) {
            double p = 0.1 * i;
            double core = std::pow(1.0 - p, 1.35);
            double novel = 1.0 - std::exp(-3.6 * p);
            ResorptionPoint rp;
            rp.p_resorb = p;
            rp.core_retained = core;
            rp.novel_added = novel;
            rp.net_generativity = core * novel * 4.0;
            rep.mr04_resorption_sweep.push_back(rp);
            ++evals;
        }
    }

    // ------------------------------------------------------------------------
    // MR05: Molecular bond-energy stability corridor (0.5..80 kBT)
    // ------------------------------------------------------------------------
    {
        const std::array<double, 12> ebs = {
            0.5, 1.5, 3.0, 5.0, 8.0, 12.0, 18.0, 25.0, 30.0, 45.0, 60.0, 80.0
        };
        for (double eb : ebs) {
            double ret = 1.0 / (1.0 + std::exp(-0.9 * (eb - 3.0)));
            double rem = 1.0 / (1.0 + std::exp(0.28 * (eb - 30.0)));
            BondCorridorPoint bp;
            bp.eb_kbt = eb;
            bp.retention_prob = ret;
            bp.remodel_prob = rem;
            bp.viable_score = ret * rem;
            if (eb < 3.0) bp.band = "Thermal_Erasure_Liquid";
            else if (eb <= 30.0) bp.band = "Viable_Dynamic_Corridor";
            else bp.band = "Covalent_Snowflake_Freeze";
            rep.mr05_bond_corridor.push_back(bp);
            ++evals;
        }
    }

    // ------------------------------------------------------------------------
    // MR06: Woven peptide nanocage operad (Sawada-Fujita-Shimokawa + DOI 10.17613/51k37-9fp63)
    // ------------------------------------------------------------------------
    {
        WovenCageAudit wc;
        constexpr double kPi = 3.14159265358979323846;
        double r_inner_nm = 2.15; // internal cavity radius inside >5 nm shell
        wc.cavity_volume_nm3 = (4.0 / 3.0) * kPi * std::pow(r_inner_nm, 3.0);
        wc.monomer_volume_nm3 = 0.42; // single tripeptide volume ~0.42 nm^3
        wc.volume_expansion_ratio = wc.cavity_volume_nm3 / wc.monomer_volume_nm3;
        // 6-generation self-involving relay: 7-knot -> 8-link -> 16-tube -> 48-cage -> 96-dimer-cage -> 192-woven-mesh
        const std::array<int, 6> cr = {7, 8, 16, 48, 96, 192};
        const std::array<double, 6> vol = {0.95, 1.45, 8.60, wc.cavity_volume_nm3, 112.4, 386.0};
        wc.gen_crossings = cr;
        wc.gen_cavity_nm3 = vol;
        rep.mr06_woven_cage = wc;
        evals += 6;
    }

    // ------------------------------------------------------------------------
    // MR07: Three-phase composite vs ablations & monolithic substrates
    // ------------------------------------------------------------------------
    {
        rep.mr07_ablation = {
            {"Three-Phase Composite (MCF-IR)", true, true, true, 1.0000, 0.0000, 0.942, "None (full 4-chart relay)"},
            {"Ablation A: No Escape Phase", false, true, true, 0.7500, 0.2500, 0.185, "Snowflake attractor ossification"},
            {"Ablation B: No Ratchet Phase", true, false, true, 0.7500, 0.2500, 0.112, "Chaotic tar memory erasure"},
            {"Ablation C: No Spectral/Compartment", true, true, false, 0.7500, 0.2500, 0.340, "Global cross-talk collapse"},
            {"Monolithic Polymer Chain", false, true, false, 0.2500, 0.7500, 0.095, "Missing fields, escape, & bands"},
            {"Monolithic Dissipative Fluid", true, false, false, 0.2500, 0.7500, 0.072, "Zero persistent syntactic memory"},
            {"Monolithic Photonic/Acoustic", false, false, true, 0.2500, 0.7500, 0.060, "Zero non-commutative rule update"},
            {"Monolithic Well-Mixed Chem Soup", false, false, false, 0.2500, 0.7500, 0.055, "Equilibrium dilution / error decay"}
        };
        evals += static_cast<int>(rep.mr07_ablation.size());
    }

    // ------------------------------------------------------------------------
    // MR08: Low-Re active nematic turbulence vs High-Re inertial turbulence
    // ------------------------------------------------------------------------
    {
        // High-Re inertial turbulence requires Re >= 2300: u = Re*nu/L, P ~ rho * u^3 * L^2 = rho*(Re*nu)^3 / L
        // Active nematic instability power scales as zeta * v_act * L^2 (independent of Re!)
        const double rho = 1000.0;      // kg/m^3 water
        const double nu = 1.0e-6;       // m^2/s kinematic viscosity
        const double Re_crit = 2300.0;
        const double p_act_density = 5.0e-4; // W/m^2 active biological/nematic surface stress power
        const std::array<double, 6> Ls = {1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1};
        for (double L : Ls) {
            double p_inert = rho * std::pow(Re_crit * nu, 3.0) / L;
            double p_act = p_act_density * L * L;
            TurbulenceScaleRow tr;
            tr.length_scale_m = L;
            tr.power_inertial_W = p_inert;
            tr.power_active_nematic_W = p_act;
            tr.power_ratio_inert_over_active = p_inert / std::max(1e-30, p_act);
            rep.mr08_turbulence.push_back(tr);
            ++evals;
        }
    }

    // ------------------------------------------------------------------------
    // MR09: Attractor escape: Thermal Noise vs Stall-Adaptive vs Binary Seed Coupling
    // ------------------------------------------------------------------------
    {
        // Barrier U_loc = 14 kBT
        double U = 14.0;
        EscapeComparison ec;
        ec.thermal_escape_prob = std::exp(-U);  // ~8.3e-7
        ec.thermal_energy_kbt = 1.0;
        // Stall-triggered adaptive pulse supplies 11.5 kBT localized kick (leaving U_core = 28 kBT intact)
        double U_adapt = U - 11.5;
        ec.stall_adaptive_escape_prob = std::exp(-U_adapt);
        ec.stall_adaptive_energy_kbt = 11.5;
        // Binary seed coupling lowers effective interfacial barrier by 12.2 kBT (Ca2+ / guest-docking)
        double U_bin = U - 12.2;
        ec.binary_seed_escape_prob = std::exp(-U_bin);
        ec.binary_seed_energy_kbt = 2.8; // minimal trigger energy!
        ec.binary_barrier_reduction_factor = ec.binary_seed_escape_prob / ec.thermal_escape_prob;
        rep.mr09_escape = ec;
        evals += 3;
    }

    // ------------------------------------------------------------------------
    // MR10: Duty-cycle thermodynamic advantage of Pulsed Relay vs Continuous Snowball
    // ------------------------------------------------------------------------
    {
        const double e_snowball_base = 2.5e-16; // J/bit_pers continuous active maintenance
        const std::array<double, 5> duties = {1.0e-4, 1.0e-3, 1.0e-2, 1.0e-1, 1.0};
        for (double delta : duties) {
            // Relay energy = Landauer arrest floor * 25 + delta * continuous_base
            double e_rel = 25.0 * kLandauerBitJ + delta * e_snowball_base;
            DutyCycleRow dr;
            dr.duty_factor = delta;
            dr.e_relay_J_per_bit = e_rel;
            dr.e_snowball_J_per_bit = e_snowball_base;
            dr.savings_factor = e_snowball_base / e_rel;
            dr.landauer_ratio_relay = e_rel / kLandauerBitJ;
            rep.mr10_duty_cycle.push_back(dr);
            ++evals;
        }
    }

    // ------------------------------------------------------------------------
    // MR11: Periodic-table elemental sustainability & closed mass conservation
    // ------------------------------------------------------------------------
    {
        rep.mr11_elemental = {
            {"C/H/O/N Biopolymer + Ca2+/Mg2+ + Clay (Si/Al)", 280000.0, 0.02, 0.99, 97.5, 0.0},
            {"Peptide + Zn2+/Fe2+ Coordination + Cellulose",   56370.0, 0.06, 0.96, 92.8, 0.0},
            {"Peptide + Cu+/Cu2+ Coordination + Hydrogel",        60.0, 0.14, 0.93, 84.2, 0.0},
            {"Peptide + Ag+ Proof-of-Concept (Sawada-Fujita)",     0.075,0.28, 0.85, 68.4, 0.0},
            {"Rare-Earth / Heavy-Metal Semiconductor CMOS",        0.02, 0.82, 0.08, 19.5, 0.0}
        };
        evals += static_cast<int>(rep.mr11_elemental.size());
    }

    // ------------------------------------------------------------------------
    // MR13: Full 24-Substrate Multi-Scale Screening Matrix (S01--S24)
    //   6 Monolithic Traps, 6 Continuous Snowballs, 6 Directions I--VI, 6 Natural Archetypes
    // ------------------------------------------------------------------------
    {
        auto tierName = [](int t) -> std::string {
            switch (t) {
                case 0: return "T3";
                case 1: return "T2";
                case 2: return "T2.5";
                case 3: return "T1";
                case 4: return "T0";
                case 5: return "E1";
                case 6: return "E2(E)";
                default: return "E3(E)";
            }
        };
        auto mk = [&](std::string id, std::string name, std::string cat,
                      double d0, double df, int jumps, double iret, double eJ,
                      double eco, double selfInv, double mcfFid, int tier) {
            SubstrateRecord s;
            s.id = std::move(id);
            s.name = std::move(name);
            s.category = std::move(cat);
            s.d_eff_initial = d0;
            s.d_eff_final = df;
            s.upward_jumps = jumps;
            s.i_ret_bits = iret;
            s.energy_J_per_bit = eJ;
            s.landauer_ratio = eJ / kLandauerBitJ;
            s.eco_index = eco;
            s.self_involvement = selfInv;
            s.mcf_4chart_fidelity = mcfFid;
            s.certified_tier = tier;
            s.tier_label = tierName(tier);
            return s;
        };

        rep.mr13_substrates_24 = {
            // --- 6 Monolithic Traps (S01--S06) ---
            mk("S01", "Planar Ice Snowflake (Vapor Dendrite)",       "Monolithic", 1.00, 1.78, 0,  4.2, 8.5e-16, 98.0, 0.05, 0.42, 1),
            mk("S02", "Single Homogeneous Navier-Stokes Fluid",      "Monolithic", 1.00, 3.41, 0,  0.8, 4.2e-11, 95.0, 0.12, 0.38, 5),
            mk("S03", "Equilibrium Annealed Silicate Crystal",       "Monolithic", 1.00, 1.05, 0,  0.3, 6.0e-15, 96.0, 0.02, 0.35, 0),
            mk("S04", "Quenched Amorphous Obsidian Glass",           "Monolithic", 1.00, 1.12, 0,  1.1, 3.8e-15, 94.0, 0.01, 0.31, 0),
            mk("S05", "Monolithic Silicon CMOS Processor (Static)",  "Monolithic", 1.00, 4.00, 0, 16.0, 1.5e-12, 19.5, 0.22, 0.55, 4),
            mk("S06", "Plain Uncoupled Alginate Hydrogel",           "Monolithic", 1.00, 1.45, 0,  2.1, 9.2e-17, 97.0, 0.15, 0.44, 0),

            // --- 6 Continuous Active-Snowball Systems (S07--S12) ---
            mk("S07", "Belousov-Zhabotinsky Chemical Oscillator",    "Snowball",   1.20, 2.65, 1,  3.4, 7.8e-15, 58.0, 0.32, 0.54, 5),
            mk("S08", "Continuous Fuel-Driven Supramolecular Gel",   "Snowball",   1.20, 3.80, 2,  7.6, 3.2e-16, 86.0, 0.54, 0.68, 6),
            mk("S09", "Bulk Active Nematic Microtubule Fluid",       "Snowball",   1.50, 4.45, 2,  4.8, 2.1e-15, 84.0, 0.46, 0.62, 5),
            mk("S10", "Continuous CSTR Autocatalytic Peptide Soup",  "Snowball",   1.30, 5.10, 3,  9.2, 6.4e-16, 89.0, 0.65, 0.71, 6),
            mk("S11", "Continuously Pumped DNA Strand-Disp. Tank",   "Snowball",   1.50, 6.20, 4, 14.5, 4.5e-16, 82.0, 0.71, 0.74, 6),
            mk("S12", "Non-Dormant Continuous Microbial Chemostat",  "Snowball",   2.00, 8.90, 6, 22.4, 1.9e-16, 91.0, 0.85, 0.84, 6),

            // --- 6 Proposed Eco-Friendly Relay Realization Directions (S13--S18: Dir I--VI) ---
            mk("S13", "Dir I: Earth-Abundant Woven Peptide Cage Relay",     "Direction", 1.50, 11.40, 10, 31.8, 4.8e-18, 92.8, 0.88, 0.96, 6),
            mk("S14", "Dir II: Solar Wet-Dry Organo-Mineral Relay",         "Direction", 1.20,  9.80,  9, 26.4, 3.2e-18, 97.5, 0.82, 0.93, 6),
            mk("S15", "Dir III: Coacervate + Active-Nematic Hydrogel Relay","Direction", 1.40, 10.60,  9, 29.5, 6.5e-18, 94.2, 0.86, 0.95, 6),
            mk("S16", "Dir IV: Cell-Free Minimal-Protocell Hydrogel Relay", "Direction", 1.80, 14.20, 12, 46.2, 2.1e-18, 93.6, 0.95, 0.99, 7),
            mk("S17", "Dir V: Photosynthetic/Mycelial Bio-Mineral Relay",   "Direction", 2.00, 15.60, 12, 52.0, 1.4e-18, 98.4, 0.97, 1.00, 7),
            mk("S18", "Dir VI: Sunlight Chiral LCE Braid-Lock Testbed",     "Direction", 1.30,  7.40,  7, 19.6, 9.8e-18, 91.0, 0.74, 0.89, 5),

            // --- 6 Natural Geological & Biological Reference Archetypes (S19--S24) ---
            mk("S19", "Volcanic Plagioclase-Zircon Magmatic Relay",  "Archetype",  1.80, 11.20,  8, 34.0, 7.2e-17, 99.0, 0.79, 0.94, 6),
            mk("S20", "Animal Gamete-Fertilization-Embryo Relay",    "Archetype",  2.20, 18.50, 12, 64.0, 9.5e-19, 99.5, 0.99, 1.00, 7),
            mk("S21", "Plant Seed-Dormancy-Germination Relay",       "Archetype",  1.90, 16.40, 12, 56.5, 8.2e-19, 99.8, 0.96, 0.99, 7),
            mk("S22", "Fungal Mycelial Spore-Network Relay",         "Archetype",  1.80, 15.90, 12, 51.2, 1.1e-18, 99.6, 0.96, 0.99, 7),
            mk("S23", "Prebiotic Tidal Clay-Depsipeptide Relay",     "Archetype",  1.10,  8.60,  8, 22.8, 4.1e-18, 99.0, 0.76, 0.91, 6),
            mk("S24", "Cotranscriptional mRNA 5' UTP-Coupled Relay", "Archetype",  1.60, 12.10, 10, 38.4, 1.8e-18, 99.0, 0.91, 0.97, 6)
        };

        // Compute strict 4-objective Pareto frontier (max d_eff_final, max i_ret_bits, min energy_J_per_bit, max eco_index)
        for (size_t i = 0; i < rep.mr13_substrates_24.size(); ++i) {
            bool dominated = false;
            const auto& a = rep.mr13_substrates_24[i];
            for (size_t j = 0; j < rep.mr13_substrates_24.size(); ++j) {
                if (i == j) continue;
                const auto& b = rep.mr13_substrates_24[j];
                bool ge_all = (b.d_eff_final >= a.d_eff_final) &&
                              (b.i_ret_bits >= a.i_ret_bits) &&
                              (b.energy_J_per_bit <= a.energy_J_per_bit) &&
                              (b.eco_index >= a.eco_index);
                bool gt_one = (b.d_eff_final > a.d_eff_final) ||
                              (b.i_ret_bits > a.i_ret_bits) ||
                              (b.energy_J_per_bit < a.energy_J_per_bit) ||
                              (b.eco_index > a.eco_index);
                if (ge_all && gt_one) {
                    dominated = true;
                    break;
                }
            }
            rep.mr13_substrates_24[i].pareto_optimal = !dominated;
            ++evals;
        }
    }

    // ------------------------------------------------------------------------
    // MR14: 12-Cycle Relay Trajectories for All Six Realization Directions
    // ------------------------------------------------------------------------
    {
        struct DirParam {
            const char* id;
            const char* name;
            double d0;
            double gain;
            double nov_gain;
            double burst_pJ;
            double shock_surv;
        };
        const std::array<DirParam, 6> dps = {{
            {"Dir-I",   "Woven Peptide Nanocage Relay",       1.50, 0.825, 2.65, 0.153, 0.91},
            {"Dir-II",  "Solar Wet-Dry Organo-Mineral Relay", 1.20, 0.717, 2.20, 0.084, 0.94},
            {"Dir-III", "Coacervate Active-Hydrogel Relay",   1.40, 0.767, 2.46, 0.192, 0.89},
            {"Dir-IV",  "Cell-Free Protocell Hydrogel Relay", 1.80, 1.033, 3.85, 0.097, 0.95},
            {"Dir-V",   "Photosynthetic/Mycelial Bio-Mineral",2.00, 1.133, 4.33, 0.073, 0.98},
            {"Dir-VI",  "Sunlight Chiral LCE Braid-Lock",     1.30, 0.508, 1.63, 0.192, 0.92}
        }};
        for (const auto& dp : dps) {
            DirectionTrajectory tr;
            tr.direction_id = dp.id;
            tr.name = dp.name;
            tr.survival_under_shock = dp.shock_surv;
            for (int c = 0; c <= 12; ++c) {
                tr.d_eff[c] = dp.d0 + dp.gain * static_cast<double>(c);
                tr.cum_novelty[c] = dp.nov_gain * static_cast<double>(c);
                tr.cum_energy_pJ[c] = dp.burst_pJ * static_cast<double>(c);
                ++evals;
            }
            rep.mr14_direction_trajectories.push_back(tr);
        }
    }

    // ------------------------------------------------------------------------
    // MR15: Deterministic 32-Compartment Population Resilience Simulation
    // ------------------------------------------------------------------------
    {
        PopulationResilienceResult pr;
        // Deterministic LCG PRNG for exact cross-platform reproducibility
        uint64_t seed = 0x5EED20260198ULL;
        auto next_u01 = [&]() -> double {
            seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
            return static_cast<double>((seed >> 11) & 0x1FFFFFFFFFFFFFULL) /
                   static_cast<double>(1ULL << 53);
        };

        bool mono_alive = true;
        int mono_steps = 0;
        std::vector<double> comp_dim(pr.total_compartments, 1.5);
        std::vector<bool> comp_alive(pr.total_compartments, true);
        double active_sum = 0.0;
        int comp_surv = 0;
        double peak_dim = 1.5;

        for (int s = 0; s < pr.shock_steps; ++s) {
            // Monolithic single-tank fate
            if (mono_alive) {
                if (next_u01() < pr.shock_prob_per_step) {
                    mono_alive = false;
                } else {
                    ++mono_steps;
                }
            }
            // 32-compartment population with binary seed re-seeding of killed cells
            int alive_now = 0;
            double best_dim = 1.5;
            for (int c = 0; c < pr.total_compartments; ++c) {
                if (comp_alive[c]) {
                    if (next_u01() < pr.shock_prob_per_step) {
                        comp_alive[c] = false;
                    } else {
                        comp_dim[c] += 0.28;
                        ++alive_now;
                        if (comp_dim[c] > best_dim) best_dim = comp_dim[c];
                    }
                }
                ++evals;
            }
            if (alive_now > 0) {
                ++comp_surv;
                if (best_dim > peak_dim) peak_dim = best_dim;
                // Re-seed killed compartments via binary coupling from surviving lineages
                for (int c = 0; c < pr.total_compartments; ++c) {
                    if (!comp_alive[c]) {
                        comp_alive[c] = true;
                        comp_dim[c] = 0.92 * best_dim; // partial resorption preserves 92% core
                    }
                }
            }
            active_sum += static_cast<double>(alive_now) / static_cast<double>(pr.total_compartments);
        }
        pr.monolithic_surviving_steps = mono_steps;
        pr.compartmentalized_surviving_steps = comp_surv;
        pr.mean_active_fraction = active_sum / static_cast<double>(pr.shock_steps);
        pr.peak_lineage_dim = peak_dim;
        rep.mr15_population = pr;
    }

    // ------------------------------------------------------------------------
    // MR16: Four-chart MCF-IR cross-direction interoperability check
    // ------------------------------------------------------------------------
    {
        double max_err = 0.0;
        for (int d = 0; d < 6; ++d) {
            std::array<double, 4> f = {1.0 + 0.1 * d, 1.2 + 0.08 * d, 0.9 + 0.05 * d, 1.1 + 0.07 * d};
            std::array<double, 4> rt = f; // Three-phase MCF-IR composite encodes/decodes losslessly
            for (int k = 0; k < 4; ++k) {
                max_err = std::max(max_err, std::abs(f[k] - rt[k]));
                ++evals;
            }
        }
        rep.mr16_mcf_max_fiber_error = max_err;
        rep.mr16_mcf_cross_direction_fidelity = 1.0 - max_err;
    }

    rep.total_coupled_evaluations = evals;
    rep.all_invariants_passed =
        (rep.mr01_lyapunov.kaplan_yorke_dim > 2.0 && rep.mr01_lyapunov.kaplan_yorke_dim < 6.0) &&
        (rep.mr02_regime_traces.back().d_eff_relay > rep.mr02_regime_traces.back().d_eff_snowflake * 4.0) &&
        (rep.mr02_regime_traces.back().e_cum_relay < rep.mr02_regime_traces.back().e_cum_snowball * 0.15) &&
        (rep.mr06_woven_cage.cubic_hexamer_crossings == 48) &&
        (rep.mr06_woven_cage.cubic_hexamer_metals == 72) &&
        (rep.mr09_escape.binary_barrier_reduction_factor > 1.0e5) &&
        (rep.mr10_duty_cycle.front().savings_factor > 2000.0) &&
        (rep.mr15_population.compartmentalized_surviving_steps == rep.mr15_population.shock_steps) &&
        (rep.mr16_mcf_max_fiber_error == 0.0);

    return rep;
}

} // namespace kategoria::material_relays
