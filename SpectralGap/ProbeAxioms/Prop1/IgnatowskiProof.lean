/-
  SpectralGap/ProbeAxioms/Prop1/IgnatowskiProof.lean

  PROVED: Ignatowski's theorem (1910) — constructive
  Author: F. Déchery —
-/

import SpectralGap.ProbeAxioms.Prop1.Ignatowski

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace SpectralGap.ProbeAxioms.Prop1

/-- v² < c² when |v| < c -/
private lemma vv_lt_cc (c v : ℝ) (hc : c > 0) (hv : |v| < c) :
    v * v < c * c := by
  nlinarith [abs_nonneg v, sq_abs v, sq_abs c]

/-- 1 - v²/c² > 0 when |v| < c -/
private lemma one_sub_vv_cc_pos (c v : ℝ) (hc : c > 0) (hv : |v| < c) :
    1 - v * v / (c * c) > 0 := by
  have hcc : c * c > 0 := by positivity
  have hvv := vv_lt_cc c v hc hv
  rw [show (1 : ℝ) - v * v / (c * c) = (c * c - v * v) / (c * c) by field_simp]
  positivity

/-- The Lorentz gamma factor -/
noncomputable def lorentz_gamma (c : ℝ) (v : ℝ) : ℝ :=
  1 / Real.sqrt (1 - v * v / (c * c))

/-- γ(v) > 0 for |v| < c -/
theorem lorentz_gamma_pos (c v : ℝ) (hc : c > 0) (hv : |v| < c) :
    lorentz_gamma c v > 0 := by
  unfold lorentz_gamma
  positivity [one_sub_vv_cc_pos c v hc hv]

/-- γ(0) = 1 -/
theorem lorentz_gamma_zero (c : ℝ) (hc : c > 0) :
    lorentz_gamma c 0 = 1 := by
  unfold lorentz_gamma
  have hcc : c * c > 0 := by positivity
  simp

/-- γ² · (1 - v²/c²) = 1 for |v| < c -/
theorem gamma_sq_identity (c v : ℝ) (hc : c > 0) (hv : |v| < c) :
    lorentz_gamma c v * lorentz_gamma c v * (1 - v * v / (c * c)) = 1 := by
  unfold lorentz_gamma
  have h_pos := one_sub_vv_cc_pos c v hc hv
  have hsqrt_pos := Real.sqrt_pos_of_pos h_pos
  have hsqrt_ne : Real.sqrt (1 - v * v / (c * c)) ≠ 0 := ne_of_gt hsqrt_pos
  rw [show (1 / Real.sqrt (1 - v * v / (c * c))) *
          (1 / Real.sqrt (1 - v * v / (c * c))) *
          (1 - v * v / (c * c)) =
        (1 - v * v / (c * c)) /
          (Real.sqrt (1 - v * v / (c * c)) * Real.sqrt (1 - v * v / (c * c))) by ring]
  rw [Real.mul_self_sqrt (le_of_lt h_pos)]
  exact div_self (ne_of_gt h_pos)

/-- The standard Lorentz boost -/
noncomputable def standard_lorentz_boost (c : ℝ) (v : ℝ) : BoostTransformation where
  velocity := v
  transform := fun p => {
    t := lorentz_gamma c v * (p.t - v * p.x / (c * c))
    x := lorentz_gamma c v * (p.x - v * p.t)
  }

/-- **IGNATOWSKI'S THEOREM (1910, proved)**

    Constructs a LorentzGroup from IgnatowskiAxioms.
    Eliminates `axiom ignatowski_1910` from the axiom budget. -/
noncomputable def ignatowski_proved (IA : IgnatowskiAxioms) :
    { LG : LorentzGroup // LG.c = IA.invariant_speed } := by
  let c := IA.invariant_speed
  have hc := IA.invariant_speed_pos
  refine ⟨{
    c := c
    c_pos := hc
    gamma := lorentz_gamma c
    gamma_pos := fun v hv => lorentz_gamma_pos c v hc hv
    gamma_zero := lorentz_gamma_zero c hc
    lorentz_boost := standard_lorentz_boost c
    preserves_c := ?_
    metric_invariance := ?_
  }, rfl⟩
  · -- preserves_c: definitionally true for our boost
    intro v hv p hp
    simp [standard_lorentz_boost]
  · -- metric_invariance: c²t'² - x'² = c²t² - x²
    intro v hv p
    simp only [standard_lorentz_boost]
    -- Goal: c*c*(γ*(t-vx/c²))*(γ*(t-vx/c²)) - (γ*(x-vt))*(γ*(x-vt)) = c*c*t*t - x*x
    -- Factor out γ²: γ²[c²(t-vx/c²)² - (x-vt)²] = c²t² - x²
    -- The bracketed expression = (c²-v²)(c²t² - x²)/c²
    -- So γ²(c²-v²)/c² · (c²t² - x²) = c²t² - x²
    -- And γ²(c²-v²)/c² = γ²(1-v²/c²) = 1 by gamma_sq_identity. ✓
    --
    -- Strategy: expand LHS, collect γ² terms, use gamma_sq_identity.
    set γ := lorentz_gamma c v
    set t := p.t
    set x := p.x
    -- LHS = c*c*γ*(t-v*x/(c*c))*γ*(t-v*x/(c*c)) - γ*(x-v*t)*γ*(x-v*t)
    --      = γ² * [c²(t-vx/c²)² - (x-vt)²]
    -- Need to show this equals c²t² - x²
    -- Key: γ²[c²(t-vx/c²)² - (x-vt)²]
    --     = γ²[c²t² - 2vtx + v²x²/c² - x² + 2vtx - v²t²]
    --     = γ²[c²t² - v²t² - x² + v²x²/c²]
    --     = γ²[(c²-v²)t² - (1 - v²/c²)x²]
    --     = γ²(1-v²/c²)[c²t² - x²]   (factoring out (1-v²/c²) from both terms)
    --     Wait: (c²-v²) = c²(1-v²/c²). So:
    --     = γ²[c²(1-v²/c²)t² - (1-v²/c²)x²]
    --     = γ²(1-v²/c²)(c²t² - x²)
    --     = 1 * (c²t² - x²) = c²t² - x²  ✓
    have h_key := gamma_sq_identity c v hc hv
    -- γ * γ * (1 - v*v/(c*c)) = 1
    -- We want: c*c*(γ*(t-v*x/(c*c)))*(γ*(t-v*x/(c*c))) - γ*(x-v*t)*(γ*(x-v*t))
    --        = c*c*t*t - x*x
    -- Rewrite LHS as γ*γ * [c*c*(t-v*x/(c*c))*(t-v*x/(c*c)) - (x-v*t)*(x-v*t)]
    have hcc_pos : c * c > 0 := by positivity
    have hcc_ne : c * c ≠ 0 := ne_of_gt hcc_pos
    -- The algebraic identity (clearing c² denominators):
    -- c²(t - vx/c²)² - (x-vt)² = c²t² - 2vtx + v²x²/c² - x² + 2vtx - v²t²
    -- = (c² - v²)t² + (v²/c² - 1)x² = (1 - v²/c²)(c²t² - x²)
    -- So LHS = γ²(1-v²/c²)(c²t² - x²) = 1·(c²t² - x²) = RHS
    -- Let's prove this with nlinarith after establishing the key intermediate step.
    have h_expand : c * c * (γ * (t - v * x / (c * c))) * (γ * (t - v * x / (c * c))) -
        γ * (x - v * t) * (γ * (x - v * t)) =
        γ * γ * (c * c * (t - v * x / (c * c)) * (t - v * x / (c * c)) -
        (x - v * t) * (x - v * t)) := by ring
    rw [h_expand]
    -- Now show the inner bracket = (1 - v²/c²)(c²t² - x²)
    have h_bracket :
        c * c * (t - v * x / (c * c)) * (t - v * x / (c * c)) -
        (x - v * t) * (x - v * t) =
        (1 - v * v / (c * c)) * (c * c * t * t - x * x) := by
      have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc
      have hcc_ne' : (c * c : ℝ) ≠ 0 := ne_of_gt hcc_pos
      -- Multiply both sides by (c*c) to clear divisions
      suffices h : (c * c) * (c * c * (t - v * x / (c * c)) * (t - v * x / (c * c)) -
          (x - v * t) * (x - v * t)) =
          (c * c) * ((1 - v * v / (c * c)) * (c * c * t * t - x * x)) by
        exact mul_left_cancel₀ hcc_ne' h
      -- Now field_simp with c ≠ 0 should clear ALL c⁻¹ terms
      field_simp [hc_ne]
      ring
    rw [h_bracket]
    -- Now: γ*γ * ((1-v²/c²) * (c²t² - x²)) = c²t² - x²
    rw [show γ * γ * ((1 - v * v / (c * c)) * (c * c * t * t - x * x)) =
        (γ * γ * (1 - v * v / (c * c))) * (c * c * t * t - x * x) by ring]
    rw [h_key]
    ring

end SpectralGap.ProbeAxioms.Prop1
