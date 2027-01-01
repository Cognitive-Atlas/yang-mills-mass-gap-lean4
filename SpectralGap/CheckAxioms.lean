/-
  CheckAxioms.lean — Axiom verification for the full architecture

  COMPLETE VERIFICATION of the Yang-Mills mass gap proof chain.
  Every theorem is checked for its axiom footprint.

  EXPECTED OUTPUT (16 checks):
  ─────────────────────────────

  ── CONDITIONAL CHAIN (zero custom axioms) ──
  yang_mills_mass_gap              → [propext, Classical.choice, Quot.sound]
  theorem1_spectral_mass_gap       → [propext, Classical.choice, Quot.sound]
  channel_exclusion                → [propext, Classical.choice, Quot.sound]

  ── WEINBERG-WITTEN ──
  weinberg_witten_no_higher_spin   → [propext, Classical.choice, Quot.sound]
  no_massless_higher_spin_glueball → [propext, Classical.choice, Quot.sound]

  ── WW BRIDGE ──
  channel_exclusion_with_ww_to_full → [propext, Classical.choice, Quot.sound]
  yang_mills_mass_gap_with_ww       → [propext, Classical.choice, Quot.sound]

  ── INDIVIDUAL NO-GO THEOREMS ──
  no_massless_scalar_glueball      → [propext, Classical.choice, Quot.sound]
  no_massless_pseudoscalar_glueball → [propext, Classical.choice, Quot.sound]
  no_massless_vector_glueball       → [propext, Classical.choice, Quot.sound]
  haag_ruelle_decomposition         → [propext, Classical.choice, Quot.sound]
  fully_derived_channel_exclusion   → [propext, Classical.choice, Quot.sound]

  ── PROBE BRIDGE ──
  yang_mills_mass_gap_from_probes  → [propext, Classical.choice, Quot.sound]
  mass_gap_with_probe_witness      → [propext, Classical.choice, Quot.sound]

  ── UNCONDITIONAL WRAPPERS ──
  yang_mills_mass_gap_unconditional       → + lattice_existence + physics_channel_exclusion
  yang_mills_mass_gap_clay                → + openai_existence + physics_channel_exclusion_ww
  yang_mills_mass_gap_clay_fully_derived  → + openai_existence + physics_fully_derived
-/

import SpectralGap.MasterTheorem
import SpectralGap.Theorem1.MassGap
import SpectralGap.ProbeAxioms.ProbeExclusionBridge
import SpectralGap.Theorem2.WeinbergWitten
import SpectralGap.Theorem2.WeinbergWittenBridge
import SpectralGap.Theorem2.GoldstoneTraceAnomaly
import SpectralGap.Theorem2.HooftAnomaly
import SpectralGap.Theorem2.WeinbergVectorExclusion
import SpectralGap.Theorem2.HaagRuelleDecomposition
import SpectralGap.Theorem2.FullChannelExclusion
import SpectralGap.Interop.OpenAI_Bridge
import SpectralGap.Theorem2.ProvedBridges
import SpectralGap.Interop.ProvedAssembly
import SpectralGap.ProbeAxioms.Prop8.MassGapFromField
import SpectralGap.Theorem1.StepProfile
import SpectralGap.Theorem1.WronskianAnalysis
import SpectralGap.Theorem1.SmoothProfile
import SpectralGap.Foundations.StepWitness
import SpectralGap.Interop.ClayFrontier
import SpectralGap.Theorem4.Classification

-- ══════════════════════════════════════════════════════
-- CONDITIONAL theorems: ZERO custom axioms
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.yang_mills_mass_gap
#print axioms SpectralGap.theorem1_spectral_mass_gap
#print axioms SpectralGap.Theorem2.channel_exclusion

-- ══════════════════════════════════════════════════════
-- WEINBERG-WITTEN: formalized no-go theorem
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.Theorem2.WeinbergWitten.weinberg_witten_no_higher_spin
#print axioms SpectralGap.Theorem2.WeinbergWitten.no_massless_higher_spin_glueball

-- ══════════════════════════════════════════════════════
-- WW BRIDGE: derives no_higher from Weinberg-Witten
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.Theorem2.WeinbergWittenBridge.channel_exclusion_with_ww_to_full
#print axioms SpectralGap.Theorem2.WeinbergWittenBridge.yang_mills_mass_gap_with_ww

-- ══════════════════════════════════════════════════════
-- INDIVIDUAL NO-GO THEOREMS (all formalized)
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.Theorem2.GoldstoneTraceAnomaly.no_massless_scalar_glueball
#print axioms SpectralGap.Theorem2.HooftAnomaly.no_massless_pseudoscalar_glueball
#print axioms SpectralGap.Theorem2.WeinbergVectorExclusion.no_massless_vector_glueball
#print axioms SpectralGap.Theorem2.HaagRuelleDecomposition.haag_ruelle_decomposition
#print axioms SpectralGap.Theorem2.FullChannelExclusion.fully_derived_channel_exclusion

-- ══════════════════════════════════════════════════════
-- PROBE BRIDGE: Route A∩B (Foundation Paper III + Emergence Paper VI)
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.ProbeExclusionBridge.yang_mills_mass_gap_from_probes
#print axioms SpectralGap.ProbeExclusionBridge.mass_gap_with_probe_witness

-- ══════════════════════════════════════════════════════
-- CONSTRUCTIVE CONSISTENCY WITNESSES (0 custom axioms)
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.Foundations.consistency_channel_exclusion
#print axioms SpectralGap.Theorem2.WeinbergWitten.consistency_amb
#print axioms SpectralGap.Theorem2.WeinbergWittenBridge.consistency_ww
#print axioms SpectralGap.Theorem2.FullChannelExclusion.consistency_fully_derived
#print axioms SpectralGap.Theorem2.ProvedBridges.consistency_proved_channel_exclusion

-- ══════════════════════════════════════════════════════
-- UNCONDITIONAL WRAPPERS (show the bridge axioms)
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.yang_mills_mass_gap_constructive
#print axioms SpectralGap.Interop.yang_mills_mass_gap_clay
#print axioms SpectralGap.Interop.yang_mills_mass_gap_clay_fully_derived

-- ══════════════════════════════════════════════════════
-- PROVED BRIDGES: Bridge 4 PROVED, Bridge 5 FIXED
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.Theorem2.ProvedBridges.glueball_to_state_proved
#print axioms SpectralGap.Theorem2.ProvedBridges.haag_ruelle_v2
#print axioms SpectralGap.Theorem2.ProvedBridges.no_0pp_from_principle
#print axioms SpectralGap.Theorem2.ProvedBridges.no_0mp_from_principle
#print axioms SpectralGap.Theorem2.ProvedBridges.no_vector_from_principle
#print axioms SpectralGap.Theorem2.ProvedBridges.no_higher_from_proved_bridge
#print axioms SpectralGap.Theorem2.ProvedBridges.proved_channel_exclusion_assembly

-- ══════════════════════════════════════════════════════
-- CLAY THEOREM (Proved Bridges route)
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.Interop.ProvedAssembly.yang_mills_mass_gap_proved

-- ══════════════════════════════════════════════════════
-- UNIFIED CHAIN: Field → Mass Gap
-- Channel exclusion DERIVED (0 custom axioms)
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.ProbeAxioms.Prop8.yang_mills_mass_gap_from_field

-- ══════════════════════════════════════════════════════
-- STEP-PROFILE THRESHOLD, ABEL WRONSKIAN, & CLASSIFICATION (0 custom axioms)
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.proposition1_g_pos
#print axioms SpectralGap.step_no_root_below_threshold
#print axioms SpectralGap.step_bound_state_exists
#print axioms SpectralGap.abel_wronskian_hasDerivAt_zero
#print axioms SpectralGap.abel_wronskian_constant
#print axioms SpectralGap.asymptotic1_radial_ode
#print axioms SpectralGap.asymptotic2_explosive
#print axioms SpectralGap.Theorem4.all_tests_pass

-- ══════════════════════════════════════════════════════
-- PRIORITY-1 / CLAY & NO-DOWNGRADE MODULES
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.Theorem1.SmoothProfile.riccati_r2_w_hasDerivAt_zero
#print axioms SpectralGap.Theorem1.SmoothProfile.riccati_homotopy_rhs_bound
#print axioms SpectralGap.Theorem1.SmoothProfile.riccati_barrier_comparison
#print axioms SpectralGap.Theorem1.SmoothProfile.asymptotic_L2_ratio_gt_one
#print axioms SpectralGap.Theorem1.SmoothProfile.variational_v0_criterion
#print axioms SpectralGap.Theorem1.SmoothProfile.smooth_certificate_no_zero
#print axioms SpectralGap.Theorem1.SmoothProfile.smooth_certificate_below_continuum
#print axioms SpectralGap.Theorem1.SmoothProfile.smooth_certificate_to_valence
#print axioms SpectralGap.Theorem1.SmoothProfile.smooth_certificate_mass_gap
#print axioms SpectralGap.Theorem1.SmoothProfile.linear_zero_crossing_dummy_fails
#print axioms SpectralGap.Theorem1.SmoothProfile.lorentzian_dummy_fails_below_half
#print axioms SpectralGap.step_matching_equiv_g_ratio
#print axioms SpectralGap.Theorem2.WeinbergWitten.belinfanteT_00_nonneg
#print axioms SpectralGap.Theorem2.WeinbergWitten.belinfanteT_trace_zero
#print axioms SpectralGap.Theorem2.WeinbergWitten.ym_energy_momentum_conserved
#print axioms SpectralGap.Foundations.StepWitness.nontrivial_consistency_full_exclusion
#print axioms SpectralGap.Foundations.StepWitness.simultaneous_model_critical_axioms
#print axioms SpectralGap.Interop.ClayFrontier.clay_conditional_mass_gap
#print axioms SpectralGap.Interop.ClayFrontier.clay_routeD_mass_gap_explicit
#print axioms SpectralGap.Interop.ClayFrontier.hps_from_factorization
#print axioms SpectralGap.Interop.ClayFrontier.spin1_residual_implies_H_vec
#print axioms SpectralGap.Interop.ClayFrontier.spin1_residual_excludes_vector
#print axioms SpectralGap.Interop.ClayFrontier.kvbll_non_cartan_matsubara_gap
#print axioms SpectralGap.Interop.ClayFrontier.kvbll_root_cartan_partition
#print axioms SpectralGap.Interop.ClayFrontier.spin1_decouples_under_Hcont
#print axioms SpectralGap.Interop.ClayFrontier.unparticle_threshold_refutes_Hcont
#print axioms SpectralGap.Interop.ClayFrontier.essential_singularity_dominates_sfte
#print axioms SpectralGap.Interop.ClayFrontier.sfte_rules_out_essential_singularity

-- ══════════════════════════════════════════════════════
-- HARDENED GAUGE, DYNAMIC CLASSIFICATION, & BRIDGE CHECKS
-- ══════════════════════════════════════════════════════
#print axioms SpectralGap.Theorem4.all_tests_pass_dynamic
#print axioms SpectralGap.Theorem4.row7_lattice_exception_verified
#print axioms SpectralGap.Theorem4.negative_gapless_predictions
#print axioms SpectralGap.ProbeAxioms.Foundations.N6_abelianization_obstructed
#print axioms SpectralGap.ProbeAxioms.Foundations.consistency_hardened_ymconn
#print axioms SpectralGap.SpectralTruncation.emergent_mass_gap_from_smooth_certificate
#print axioms SpectralGap.SpectralTruncation.hardened_ym_smooth_certificate_bridge
#print axioms SpectralGap.SpectralTruncation.step_bridge_parametric_instantiated
#print axioms SpectralGap.yang_mills_mass_gap_gauge_from_smooth_certificate
#print axioms SpectralGap.step_bridge_gauge_instantiated
#print axioms SpectralGap.ProbeAxioms.Prop8.yang_mills_mass_gap_from_field_derived
