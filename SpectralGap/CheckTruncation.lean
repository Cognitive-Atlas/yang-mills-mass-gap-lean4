/-
  SpectralGap/CheckTruncation.lean

  AXIOM AUDIT for the Emergent Route (v3 — unified).
  Checks what axioms each theorem uses.

  THE DISTINCTION:
  - Wightman = informational constraints of observation (Foundation Paper III)
  - Hilbert = mathematical syntax that projects (constitutive linearity)
  - RAGE = linear systems cannot form bound states (Emergence Paper 0 Th.1)
  - Th.3-A = kinematic observables faithfully transmitted (Emergence Paper 0 Th.3)
-/

import SpectralGap.SpectralTruncation.CoupledNLSystem
import SpectralGap.SpectralTruncation.EmergentExistence

open SpectralGap.SpectralTruncation
open SpectralGap.Foundations

-- ═══════════════════════════════════════════
-- AXIOM AUDIT — Spectral Truncation theorems (0 custom axioms expected)
-- ═══════════════════════════════════════════

-- CoupledNLSystem.lean — the spectral truncation theorem (Emergence Paper 0 Th.3)
#print axioms general_spectral_truncation
#print axioms mass_gap_survives_truncation
#print axioms ym_mass_gap_from_truncation
#print axioms gap_survives_hilbert_truncation

-- EmergentExistence.lean — the two chains + unified
#print axioms emergent_mass_gap_v2
#print axioms emergent_mass_gap_via_exclusion
#print axioms emergent_mass_gap_unified

-- Expected output:
--
-- SPECTRAL TRUNCATION THEOREMS (0 custom axioms):
-- general_spectral_truncation           → [propext, Classical.choice, Quot.sound]
-- mass_gap_survives_truncation → [propext, Classical.choice, Quot.sound]
-- ym_mass_gap_from_truncation  → [propext, Classical.choice, Quot.sound]
-- gap_survives_hilbert_truncation → [propext, Classical.choice, Quot.sound]
--
-- MASS GAP THEOREMS (1 bridge axiom):
-- emergent_mass_gap_v2             → [..., wightman_from_observation]
-- emergent_mass_gap_via_exclusion  → [..., wightman_from_observation]
-- emergent_mass_gap_unified        → [..., wightman_from_observation]
--
-- BRIDGE AXIOM CONTENT:
-- wightman_from_observation = "observing NL-YM via probes (A1-A3)
--   produces a framework satisfying Wightman W1-W6"
--   CONTENT: Foundation Paper III Proposition 7
--   NATURE: informational constraint, NOT spectral truncation
--
-- COMPARISON:
-- OLD: openai_existence
--   = "a Wightman QFT for YM exists" (opaque, 100K Lean)
-- NEW: wightman_from_observation
--   = "observation of NL-YM satisfies Wightman" (Foundation Paper III, transparent)
--
-- The spectral truncation (Th.3-A) is a THEOREM (0 axioms), not an axiom.
-- The gap formation (NL self-trapping) is in the nonlinear dynamics, pre-spectral truncation.
-- The gap survival is Th.3-A (kinematic → faithful).
-- The gap inexplicability within D is RAGE + Th.3-B.
