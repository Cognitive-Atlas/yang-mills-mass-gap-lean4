/-
  SpectralGap/Theorem2/ConditionalMassGap.lean

  ZERO-AXIOM CONDITIONAL ARCHITECTURE

  Assembly of the full Theorem 2 (Emergence Paper VI §7.5):
  If a non-trivial quantum Yang-Mills theory exists satisfying
  the Wightman axioms, then Δ > 0.

  PROOF STRUCTURE (proof by contradiction):
  ─────────────────────────────────────────
  1. By spectral condition (Wightman W2): Δ ≥ 0      [mass_gap_nonneg]
  2. By channel exclusion: Δ ≠ 0                      [channel_exclusion]
  3. Therefore Δ > 0.                                 [lt_of_le_of_ne]

  The non-trivial work is in step 2 (GlueballExclusion.lean),
  where Lean performs a 4-way case analysis.

  ZERO AXIOMS: The parameter `H : ChannelExclusionHypotheses` carries
  all physics inputs. No `axiom` declarations.

  Reference: Emergence Paper VI, §7.5, Table 6 (all 11 steps).
-/

import SpectralGap.Foundations.PhysicalAxioms
import SpectralGap.Theorem2.GlueballExclusion

import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace SpectralGap.Theorem2

open SpectralGap.Foundations

/-! ## Theorem 2 — The mass gap is positive -/

/-- **Theorem 2** (Mass gap — conditional on existence).

    Let G be a compact simple Lie group.
    If a non-trivial quantum Yang-Mills theory with gauge group G
    exists on ℝ⁴ satisfying the Wightman axioms, then Δ > 0.

    Main text, §7.5:
    "If a non-trivial quantum Yang-Mills theory with gauge group G
    exists on ℝ⁴ satisfying the Wightman axioms, then Δ > 0."

    PROOF:
    1. Δ ≥ 0 (spectral condition, field of YMTheoryData)
    2. Δ ≠ 0 (channel exclusion, from H : ChannelExclusionHypotheses)
    3. Therefore Δ > 0.

    This proof is NON-TRIVIAL because step 2 requires the full
    channel exclusion case analysis (GlueballExclusion.lean).
    The mass gap positivity is DERIVED, not assumed. -/
theorem theorem2 {IsYM : YMTheoryData → Prop}
    (H : ChannelExclusionHypotheses IsYM)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial) :
    ym_mass_gap T > 0 := by
  -- Step 1: Δ ≥ 0 from the spectral condition (Wightman W2)
  have h_nonneg : ym_mass_gap T ≥ 0 := mass_gap_nonneg T hw
  -- Step 2: Δ ≠ 0 from channel exclusion (all physics in H)
  have h_ne : ym_mass_gap T ≠ 0 := channel_exclusion H T hym hw hnt
  -- Step 3: Δ ≥ 0 and Δ ≠ 0 imply Δ > 0
  exact lt_of_le_of_ne h_nonneg h_ne.symm

end SpectralGap.Theorem2
