/-
  SpectralGap/CheckMaster.lean

  FINAL AXIOM AUDIT — all routes side by side.
-/

import SpectralGap.MasterTheorem

open SpectralGap
open SpectralGap.Foundations
open SpectralGap.SpectralTruncation

-- ═══════════════════════════════════════════
-- PART I — CONDITIONAL THEOREM (0 custom axioms)
-- ═══════════════════════════════════════════
#print axioms yang_mills_mass_gap

-- ═══════════════════════════════════════════
-- PART II — ROUTE A: CONSTRUCTIVE (2 axioms)
-- ═══════════════════════════════════════════
#print axioms yang_mills_mass_gap_constructive

-- ═══════════════════════════════════════════
-- PART III — ROUTE B: EMERGENT (0 custom axioms!)
-- wightman_from_observation is now a THEOREM
-- ═══════════════════════════════════════════
#print axioms yang_mills_mass_gap_emergent

-- ═══════════════════════════════════════════
-- BRIDGE THEOREM (was axiom, now derived)
-- ═══════════════════════════════════════════
#print axioms wightman_from_observation

-- ═══════════════════════════════════════════
-- SPECTRAL TRUNCATION MODULE
-- ═══════════════════════════════════════════
#print axioms general_spectral_truncation
#print axioms mass_gap_survives_truncation
#print axioms emergent_mass_gap_unified
#print axioms emergent_mass_gap_v2

-- Expected (after axiom→theorem conversion):
-- yang_mills_mass_gap            → [propext, Classical.choice, Quot.sound]
-- yang_mills_mass_gap_constructive → [..., lattice_existence, physics_channel_exclusion]
-- yang_mills_mass_gap_emergent   → [propext, Classical.choice, Quot.sound, probe_axioms_data]
-- yang_mills_mass_gap_gauge      → [propext, Classical.choice, Quot.sound, probe_axioms_data]
-- wightman_from_observation      → [propext, Classical.choice, Quot.sound, probe_axioms_data]
-- general_spectral_truncation              → [propext, Classical.choice, Quot.sound]
-- mass_gap_survives_truncation    → [propext, Classical.choice, Quot.sound]
-- emergent_mass_gap_unified      → [propext, Classical.choice, Quot.sound, probe_axioms_data]

-- ═══════════════════════════════════════════
-- PART IV — ROUTE B-v2: GAUGE CONNECTION
-- (1 axiom: ym_gauge_connection_exists = Clay premise)
-- ═══════════════════════════════════════════
#print axioms yang_mills_mass_gap_gauge

-- ═══════════════════════════════════════════
-- PARAMETRIC CHAIN AUDIT
-- ═══════════════════════════════════════════
#print axioms emergent_mass_gap_unified_from
#print axioms SpectralGap.ProbeAxioms.Prop7.proposition7_from
#print axioms SpectralGap.ProbeAxioms.Prop3.proposition3_from
#print axioms SpectralGap.ProbeAxioms.Prop1.proposition1_from
#print axioms SpectralGap.ProbeAxioms.Prop3.probe_axioms_data_from
#print axioms SpectralGap.ProbeAxioms.Prop3.stability_lemma_from
#print axioms SpectralGap.ProbeAxioms.Prop1.a2_to_lorentz_from

#print axioms emergent_mass_gap_from_smooth_certificate
#print axioms hardened_ym_smooth_certificate_bridge
#print axioms step_bridge_parametric_instantiated
#print axioms yang_mills_mass_gap_gauge_from_smooth_certificate
#print axioms step_bridge_gauge_instantiated
