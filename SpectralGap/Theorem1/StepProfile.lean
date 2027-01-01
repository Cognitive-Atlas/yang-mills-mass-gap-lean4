/-
  **StepProfile.lean**

  Complete Calculus Proof of the Exact Step-Profile Threshold & Positivity
  (Zero custom axioms — verified solely against Lean core + Mathlib).

  Mathematical content (Main text, §3.1):
  ─────────────────────────────────────────
  For the step-function profile F(r) = π θ(R - r) (κ = -1), the matching
  conditions at r = R yield the transcendental equation for y = ε/M_q ∈ (-1, 1):

    y = g(ξ √(1 - y²)),   where  ξ = M_q R / ℏc > 0,
                                 g(x) = (1 - (1+x) e^{-2x}) / x.

  What is proved rigorously in this file (0 custom axioms):
  1. `proposition1_g_pos`: g(x) > 0 for all x > 0 (MVT on h(x) = x g(x)).
  2. `g_ratio_lower_bound`: g(x) > 1 - (2/3) x² for all x > 0
     (twice-applied MVT on δ_low''(x) = 4x (1 - e^{-2x}) > 0).
  3. `step_no_root_below_threshold`: whenever ξ > 0 and ξ² ≤ 3/4 (i.e. ξ ≤ √3/2),
     there is NO bound state y ∈ (-1, 1) solving y = g(ξ √(1 - y²)).
  4. `g_ratio_upper_bound`: g(x) < 1 - (2/3) x² + (4/3) x³ for all x > 0
     (thrice-applied MVT on exp(-2x) > 1 - 2x + 2x² - (4/3)x³).
  5. `step_bound_state_exists`: whenever ξ > 0 and ξ² > 3/4 (i.e. ξ > √3/2,
     exact critical radius R_c = √3 ℏc / (2 M_q)), there EXISTS a strictly positive
     bound state y ∈ (0, 1) solving y = g(ξ √(1 - y²)) (Mathlib IVT).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import SpectralGap.Theorem1.DiracOperator

set_option autoImplicit false

open Filter

namespace SpectralGap

/-! ## Definitions -/

/-- h(x) = 1 - (1+x) exp(-2x).  Paper: "Define h(x) = x g(x)". -/
noncomputable def h_aux (x : ℝ) : ℝ := 1 - (1 + x) * Real.exp (-2 * x)

/-- g(x) = h(x)/x.  Paper Eq. (6). -/
noncomputable def g_ratio (x : ℝ) : ℝ := h_aux x / x

/-! ## Step 1: h(0) = 0 and derivatives -/

theorem h_aux_zero : h_aux 0 = 0 := by
  simp [h_aux, Real.exp_zero]

/-- h_aux is differentiable everywhere. -/
theorem h_aux_differentiable : Differentiable ℝ h_aux := by
  unfold h_aux; fun_prop

private theorem hasDerivAt_one_add_x (x : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
  have h := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; simp [Pi.add_apply]
  · norm_num

private theorem hasDerivAt_exp_neg2x (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * x) * (-2)) x := by
  have h := ((hasDerivAt_id x).const_mul (-2 : ℝ)).exp
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y
    simp [mul_comm]
  · simp [mul_comm]

private theorem hasDerivAt_prod (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x) * Real.exp (-2 * x))
      (1 * Real.exp (-2 * x) + (1 + x) * (Real.exp (-2 * x) * (-2))) x := by
  have h := (hasDerivAt_one_add_x x).mul (hasDerivAt_exp_neg2x x)
  refine h.congr_of_eventuallyEq ?_
  · filter_upwards with y; simp [Pi.mul_apply]

/-- The derivative of h_aux is (1 + 2x) exp(-2x). -/
theorem h_aux_hasDerivAt (x : ℝ) :
    HasDerivAt h_aux ((1 + 2 * x) * Real.exp (-2 * x)) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_prod x)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; simp [Pi.sub_apply, h_aux]
  · ring

theorem h_aux_deriv_pos (x : ℝ) (hx : x > 0) :
    (1 + 2 * x) * Real.exp (-2 * x) > 0 := by
  apply mul_pos
  · linarith
  · exact Real.exp_pos _

/-- Strictly increasing helper: if f(0) = 0, f is differentiable, and f'(c) > 0 for all c > 0,
    then f(x) > 0 for all x > 0. -/
private theorem pos_of_zero_and_deriv_pos
    (f f' : ℝ → ℝ)
    (hf0 : f 0 = 0)
    (hf_diff : Differentiable ℝ f)
    (hf_deriv : ∀ c : ℝ, HasDerivAt f (f' c) c)
    (hf'_pos : ∀ c : ℝ, c > 0 → f' c > 0)
    (x : ℝ) (hx : x > 0) : f x > 0 := by
  suffices hs : f x - f 0 > 0 by linarith [hf0]
  have h_cont : ContinuousOn f (Set.Icc 0 x) := hf_diff.continuous.continuousOn
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hx h_cont (fun y _ => hf_deriv y)
  have hpos : f' c > 0 := hf'_pos c hc_mem.1
  rw [hc_eq] at hpos
  have hx_sub : (0 : ℝ) < x - 0 := by linarith
  exact (div_pos_iff.mp hpos).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.mpr hx_sub.le))

theorem h_aux_pos (x : ℝ) (hx : x > 0) : h_aux x > 0 :=
  pos_of_zero_and_deriv_pos h_aux (fun y => (1 + 2 * y) * Real.exp (-2 * y))
    h_aux_zero h_aux_differentiable h_aux_hasDerivAt h_aux_deriv_pos x hx

/-- **Proposition 1** (Main text, §3.1): g(x) > 0 for all x > 0. -/
theorem proposition1_g_pos (x : ℝ) (hx : x > 0) : g_ratio x > 0 := by
  unfold g_ratio
  exact div_pos (h_aux_pos x hx) hx

theorem g_ratio_continuousOn_pos :
    ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn g_ratio (Set.Icc a b) := by
  intro a b ha _
  unfold g_ratio
  refine ContinuousOn.div h_aux_differentiable.continuous.continuousOn continuousOn_id ?_
  intro x hx
  exact ne_of_gt (lt_of_lt_of_le ha hx.1)

/-! ## Step 2: Exact Subcritical No-Bound-State Theorem (ξ ≤ √3/2) -/

private noncomputable def deltaLower (x : ℝ) : ℝ :=
  h_aux x - (x - (2 / 3 : ℝ) * x ^ 3)

private noncomputable def deltaLower1 (x : ℝ) : ℝ :=
  (1 + 2 * x) * Real.exp (-2 * x) - (1 - 2 * x ^ 2)

private theorem deltaLower_zero : deltaLower 0 = 0 := by
  simp [deltaLower, h_aux_zero]

private theorem deltaLower1_zero : deltaLower1 0 = 0 := by
  simp [deltaLower1]

private theorem deltaLower_hasDerivAt (x : ℝ) :
    HasDerivAt deltaLower (deltaLower1 x) x := by
  have hpoly : HasDerivAt (fun y : ℝ => y - (2 / 3 : ℝ) * y ^ 3) (1 - 2 * x ^ 2) x := by
    have hp := (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
    have hs := (hasDerivAt_id x).sub hp
    refine (hs.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp
    · norm_num; ring
  have h := (h_aux_hasDerivAt x).sub hpoly
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; simp [deltaLower]
  · simp [deltaLower1]

private theorem deltaLower1_hasDerivAt (x : ℝ) :
    HasDerivAt deltaLower1 (4 * x * (1 - Real.exp (-2 * x))) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp
    · norm_num
  have hprod := h1.mul (hasDerivAt_exp_neg2x x)
  have hq : HasDerivAt (fun y : ℝ => 1 - 2 * y ^ 2) (-4 * x) x := by
    have hp := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
    have h := (hasDerivAt_const x (1 : ℝ)).sub hp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp
    · ring
  have h := hprod.sub hq
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; simp [deltaLower1]
  · ring

private theorem deltaLower1_deriv_pos (x : ℝ) (hx : x > 0) :
    4 * x * (1 - Real.exp (-2 * x)) > 0 := by
  have hexp : Real.exp (-2 * x) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact mul_pos (by linarith) (by linarith)

/-- Exact lower bound: g(x) > 1 - (2/3) x² for all x > 0. -/
theorem g_ratio_lower_bound (x : ℝ) (hx : x > 0) :
    g_ratio x > 1 - (2 / 3 : ℝ) * x ^ 2 := by
  have hdiff_d1 : Differentiable ℝ deltaLower1 := by
    unfold deltaLower1; fun_prop
  have h_d1_pos : ∀ c : ℝ, c > 0 → deltaLower1 c > 0 :=
    fun c hc => pos_of_zero_and_deriv_pos deltaLower1 (fun y => 4 * y * (1 - Real.exp (-2 * y)))
      deltaLower1_zero hdiff_d1 deltaLower1_hasDerivAt deltaLower1_deriv_pos c hc
  have hdiff_d0 : Differentiable ℝ deltaLower := by
    unfold deltaLower h_aux; fun_prop
  have h_d0_pos : deltaLower x > 0 :=
    pos_of_zero_and_deriv_pos deltaLower deltaLower1
      deltaLower_zero hdiff_d0 deltaLower_hasDerivAt h_d1_pos x hx
  have hh : h_aux x > x - (2 / 3 : ℝ) * x ^ 3 := by
    unfold deltaLower at h_d0_pos; linarith
  have hdiv : h_aux x / x > (x - (2 / 3 : ℝ) * x ^ 3) / x := div_lt_div_of_pos_right hh hx
  have hxne : x ≠ 0 := ne_of_gt hx
  have heq : (x - (2 / 3 : ℝ) * x ^ 3) / x = 1 - (2 / 3 : ℝ) * x ^ 2 := by
    field_simp [hxne]
  unfold g_ratio
  linarith

/-- **Subcritical Step-Profile Non-Existence** (`ξ ≤ √3/2`, i.e., `ξ² ≤ 3/4`):
    No bound state `y ∈ (-1, 1)` satisfies the matching equation `g(ξ √(1 - y²)) = y`. -/
theorem step_no_root_below_threshold
    (ξ : ℝ) (hξ_pos : ξ > 0) (hξ_le : ξ ^ 2 ≤ 3 / 4)
    (y : ℝ) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    g_ratio (ξ * Real.sqrt (1 - y ^ 2)) ≠ y := by
  have hy_abs : 1 - y ^ 2 > 0 := by nlinarith [hy.1, hy.2]
  have hsqrt_pos : Real.sqrt (1 - y ^ 2) > 0 := Real.sqrt_pos.mpr hy_abs
  have hx_pos : ξ * Real.sqrt (1 - y ^ 2) > 0 := mul_pos hξ_pos hsqrt_pos
  rcases le_or_gt y 0 with hy_le | hy_pos
  · have hg_pos : g_ratio (ξ * Real.sqrt (1 - y ^ 2)) > 0 := proposition1_g_pos _ hx_pos
    linarith
  · have hlow := g_ratio_lower_bound _ hx_pos
    have hsq : (ξ * Real.sqrt (1 - y ^ 2)) ^ 2 = ξ ^ 2 * (1 - y ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hy_abs)]
    have hbound1 : (2 / 3 : ℝ) * (ξ * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ (1 - y ^ 2) / 2 := by
      rw [hsq]
      nlinarith
    have hbound2 : (1 + y ^ 2) / 2 > y := by nlinarith [hy.2]
    linarith

/-! ## Step 3: Exact Supercritical Existence Theorem (ξ > √3/2) -/

private noncomputable def expPolyErr (x : ℝ) : ℝ :=
  Real.exp (-2 * x) - (1 - 2 * x + 2 * x ^ 2 - (4 / 3 : ℝ) * x ^ 3)

private noncomputable def expPolyErr1 (x : ℝ) : ℝ :=
  -2 * Real.exp (-2 * x) - (-2 + 4 * x - 4 * x ^ 2)

private noncomputable def expPolyErr2 (x : ℝ) : ℝ :=
  4 * Real.exp (-2 * x) - (4 - 8 * x)

private theorem expPolyErr_zero : expPolyErr 0 = 0 := by simp [expPolyErr]
private theorem expPolyErr1_zero : expPolyErr1 0 = 0 := by simp [expPolyErr1]
private theorem expPolyErr2_zero : expPolyErr2 0 = 0 := by simp [expPolyErr2]

private theorem expPolyErr2_hasDerivAt (x : ℝ) :
    HasDerivAt expPolyErr2 (8 * (1 - Real.exp (-2 * x))) x := by
  have h1 := (hasDerivAt_exp_neg2x x).const_mul (4 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => 4 - 8 * y) (-8) x := by
    have h := (hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_id x).const_mul (8 : ℝ))
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp
    · norm_num
  have h := h1.sub h2
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; simp [expPolyErr2]
  · ring

private theorem expPolyErr1_hasDerivAt (x : ℝ) :
    HasDerivAt expPolyErr1 (expPolyErr2 x) x := by
  have h1 := (hasDerivAt_exp_neg2x x).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ => -2 + 4 * y - 4 * y ^ 2) (4 - 8 * x) x := by
    have ha := (hasDerivAt_const x (-2 : ℝ)).add ((hasDerivAt_id x).const_mul (4 : ℝ))
    have hb := (hasDerivAt_pow 2 x).const_mul (4 : ℝ)
    have hc := ha.sub hb
    refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp
    · ring
  have h := h1.sub h2
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; simp [expPolyErr1]
  · simp [expPolyErr2]; ring

private theorem expPolyErr_hasDerivAt (x : ℝ) :
    HasDerivAt expPolyErr (expPolyErr1 x) x := by
  have h2 : HasDerivAt (fun y : ℝ => 1 - 2 * y + 2 * y ^ 2 - (4 / 3 : ℝ) * y ^ 3)
      (-2 + 4 * x - 4 * x ^ 2) x := by
    have ha := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ))
    have hb := ha.add ((hasDerivAt_pow 2 x).const_mul (2 : ℝ))
    have hc := hb.sub ((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ))
    refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp
    · norm_num; ring
  have h := (hasDerivAt_exp_neg2x x).sub h2
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; simp [expPolyErr]
  · simp [expPolyErr1]; ring

/-- Exact upper bound: g(x) < 1 - (2/3) x² + (4/3) x³ for all x > 0. -/
theorem g_ratio_upper_bound (x : ℝ) (hx : x > 0) :
    g_ratio x < 1 - (2 / 3 : ℝ) * x ^ 2 + (4 / 3 : ℝ) * x ^ 3 := by
  have hd2 : Differentiable ℝ expPolyErr2 := by unfold expPolyErr2; fun_prop
  have hd1 : Differentiable ℝ expPolyErr1 := by unfold expPolyErr1; fun_prop
  have hd0 : Differentiable ℝ expPolyErr := by unfold expPolyErr; fun_prop
  have hp2 : ∀ c : ℝ, c > 0 → expPolyErr2 c > 0 := by
    intro c hc
    refine pos_of_zero_and_deriv_pos expPolyErr2 (fun y => 8 * (1 - Real.exp (-2 * y)))
      expPolyErr2_zero hd2 expPolyErr2_hasDerivAt (fun y hy => by
        have hexp : Real.exp (-2 * y) < 1 := by
          rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
        linarith) c hc
  have hp1 : ∀ c : ℝ, c > 0 → expPolyErr1 c > 0 :=
    fun c hc => pos_of_zero_and_deriv_pos expPolyErr1 expPolyErr2
      expPolyErr1_zero hd1 expPolyErr1_hasDerivAt hp2 c hc
  have hp0 : expPolyErr x > 0 :=
    pos_of_zero_and_deriv_pos expPolyErr expPolyErr1
      expPolyErr_zero hd0 expPolyErr_hasDerivAt hp1 x hx
  have hexp_gt : Real.exp (-2 * x) > 1 - 2 * x + 2 * x ^ 2 - (4 / 3 : ℝ) * x ^ 3 := by
    unfold expPolyErr at hp0; linarith
  have hmul : (1 + x) * Real.exp (-2 * x) >
      (1 + x) * (1 - 2 * x + 2 * x ^ 2 - (4 / 3 : ℝ) * x ^ 3) :=
    mul_lt_mul_of_pos_left hexp_gt (by linarith)
  have hh_lt : h_aux x < x - (2 / 3 : ℝ) * x ^ 3 + (4 / 3 : ℝ) * x ^ 4 := by
    unfold h_aux
    linarith [show (1 + x) * (1 - 2 * x + 2 * x ^ 2 - (4 / 3 : ℝ) * x ^ 3) =
      1 - x + (2 / 3 : ℝ) * x ^ 3 - (4 / 3 : ℝ) * x ^ 4 by ring]
  have hdiv : h_aux x / x < (x - (2 / 3 : ℝ) * x ^ 3 + (4 / 3 : ℝ) * x ^ 4) / x :=
    div_lt_div_of_pos_right hh_lt hx
  have hxne : x ≠ 0 := ne_of_gt hx
  have heq : (x - (2 / 3 : ℝ) * x ^ 3 + (4 / 3 : ℝ) * x ^ 4) / x =
      1 - (2 / 3 : ℝ) * x ^ 2 + (4 / 3 : ℝ) * x ^ 3 := by
    field_simp [hxne]
  unfold g_ratio
  linarith

/-- **Supercritical Step-Profile Existence** (`ξ > √3/2`, i.e., `ξ² > 3/4`):
    By Mathlib's `intermediate_value_Icc'`, there exists a strictly positive bound state
    `y ∈ (0, 1)` solving `g(ξ √(1 - y²)) = y`.
    Combined with `step_no_root_below_threshold`, this establishes `ξ_c = √3/2` rigorously
    with zero custom axioms. -/
theorem step_bound_state_exists
    (ξ : ℝ) (hξ_pos : ξ > 0) (hξ_gt : ξ ^ 2 > 3 / 4) :
    ∃ y ∈ Set.Ioo (0 : ℝ) 1, g_ratio (ξ * Real.sqrt (1 - y ^ 2)) = y := by
  let c : ℝ := (1 / 2 + (2 / 3 : ℝ) * ξ ^ 2) / 2
  have hc_gt : c > 1 / 2 := by dsimp [c]; linarith
  have hc_lt : c < (2 / 3 : ℝ) * ξ ^ 2 := by dsimp [c]; linarith
  let b1 : ℝ := (2 * c - 1) / (c ^ 2 + 1)
  let b2 : ℝ := 1 / (2 * c + 2)
  let b3 : ℝ := ((2 / 3 : ℝ) * ξ ^ 2 - c) / (2 * ((4 / 3 : ℝ) * ξ ^ 3 + 1))
  have hb1 : 0 < b1 := div_pos (by linarith) (by positivity)
  have hb2 : 0 < b2 := div_pos zero_lt_one (by linarith)
  have hb3 : 0 < b3 := div_pos (by linarith) (by positivity)
  let u : ℝ := min (1 / 2) (min b1 (min b2 b3))
  have hu_pos : 0 < u := lt_min (by norm_num) (lt_min hb1 (lt_min hb2 hb3))
  have hu_half : u ≤ 1 / 2 := min_le_left _ _
  have hu_b1 : u ≤ b1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu_b2 : u ≤ b2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu_b3 : u ≤ b3 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let y₁ : ℝ := Real.sqrt (1 - u ^ 2)
  have h1u2_pos : 0 < 1 - u ^ 2 := by nlinarith
  have h1u2_lt1 : 1 - u ^ 2 < 1 := by nlinarith
  have hy₁_pos : 0 < y₁ := Real.sqrt_pos.mpr h1u2_pos
  have hy₁_lt1 : y₁ < 1 := by
    calc y₁ = Real.sqrt (1 - u ^ 2) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h1u2_pos) (by nlinarith)
      _ = 1 := Real.sqrt_one
  -- Show 1 - c * u^2 ≤ y₁
  have hcu2_nonneg : 0 ≤ 1 - c * u ^ 2 := by
    have : c * u ≤ c * b2 := mul_le_mul_of_nonneg_left hu_b2 (by linarith)
    have hc_b2 : c * b2 = c / (2 * c + 2) := by dsimp [b2]; ring
    have hc_frac : c / (2 * c + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith
  have hsq_cmp : (1 - c * u ^ 2) ^ 2 ≤ 1 - u ^ 2 := by
    have hc_u2 : c ^ 2 * u ^ 2 < 2 * c - 1 := by
      have : u ≤ (2 * c - 1) / (c ^ 2 + 1) := hu_b1
      have hcu : u * (c ^ 2 + 1) ≤ 2 * c - 1 := (le_div_iff₀ (by positivity)).mp this
      nlinarith [show u ^ 2 < u by nlinarith]
    nlinarith
  have hy₁_lower : 1 - c * u ^ 2 ≤ y₁ := by
    dsimp [y₁]
    exact Real.le_sqrt_of_sq_le hsq_cmp
  -- Show g_ratio (ξ * u) < 1 - c * u^2 ≤ y₁
  have hxu_pos : 0 < ξ * u := mul_pos hξ_pos hu_pos
  have hup := g_ratio_upper_bound (ξ * u) hxu_pos
  have hcub : (4 / 3 : ℝ) * (ξ * u) ^ 3 < ((2 / 3 : ℝ) * ξ ^ 2 - c) * u ^ 2 := by
    have hu_mul : u * (2 * ((4 / 3 : ℝ) * ξ ^ 3 + 1)) ≤ (2 / 3 : ℝ) * ξ ^ 2 - c :=
      (le_div_iff₀ (by positivity)).mp hu_b3
    have hlin : (4 / 3 : ℝ) * ξ ^ 3 * u < (2 / 3 : ℝ) * ξ ^ 2 - c := by nlinarith
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
    calc (4 / 3 : ℝ) * (ξ * u) ^ 3
        = ((4 / 3 : ℝ) * ξ ^ 3 * u) * u ^ 2 := by ring
      _ < ((2 / 3 : ℝ) * ξ ^ 2 - c) * u ^ 2 := mul_lt_mul_of_pos_right hlin hu2_pos
  have hg_lt_y1 : g_ratio (ξ * u) < y₁ := by
    have hmul_sq : (ξ * u) ^ 2 = ξ ^ 2 * u ^ 2 := by ring
    linarith
  -- Express g(ξ * u) in terms of y₁: 1 - y₁^2 = u^2 so √(1 - y₁^2) = u
  have hsqrt_y1 : Real.sqrt (1 - y₁ ^ 2) = u := by
    have hy1_sq : y₁ ^ 2 = 1 - u ^ 2 := by
      dsimp [y₁]; exact Real.sq_sqrt (le_of_lt h1u2_pos)
    rw [hy1_sq, sub_sub_cancel, Real.sqrt_sq (le_of_lt hu_pos)]
  -- Apply IVT to F(y) = g_ratio (ξ * √(1 - y^2)) - y on [0, y₁]
  let F : ℝ → ℝ := fun y => g_ratio (ξ * Real.sqrt (1 - y ^ 2)) - y
  have hF0 : F 0 > 0 := by
    dsimp [F]
    have hs : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hs, mul_one, sub_zero]
    exact proposition1_g_pos ξ hξ_pos
  have hF1 : F y₁ < 0 := by
    dsimp [F]
    rw [hsqrt_y1]
    linarith
  have hF_cont : ContinuousOn F (Set.Icc 0 y₁) := by
    have hinner : ContinuousOn (fun y : ℝ => ξ * Real.sqrt (1 - y ^ 2)) (Set.Icc 0 y₁) := by
      refine continuousOn_const.mul ?_
      exact ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2))
    have hnz : ∀ y ∈ Set.Icc (0 : ℝ) y₁, ξ * Real.sqrt (1 - y ^ 2) ≠ 0 := by
      intro y hy
      have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2, hy₁_lt1]
      exact ne_of_gt (mul_pos hξ_pos (Real.sqrt_pos.mpr h1y2))
    have hg_cont : ContinuousOn (fun y => g_ratio (ξ * Real.sqrt (1 - y ^ 2))) (Set.Icc 0 y₁) := by
      unfold g_ratio
      exact (h_aux_differentiable.continuous.comp_continuousOn hinner).div hinner hnz
    exact hg_cont.sub continuousOn_id
  have h_mem : (0 : ℝ) ∈ Set.Icc (F y₁) (F 0) := ⟨le_of_lt hF1, le_of_lt hF0⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' (le_of_lt hy₁_pos) hF_cont h_mem
  have hy_pos : 0 < y := by
    rcases eq_or_lt_of_le hy_mem.1 with h0 | hpos
    · exfalso; rw [← h0] at hy_eq; linarith
    · exact hpos
  have hy_lt1 : y < 1 := lt_of_le_of_lt hy_mem.2 hy₁_lt1
  refine ⟨y, ⟨hy_pos, hy_lt1⟩, ?_⟩
  dsimp [F] at hy_eq
  linarith

/-- Combined Phase-1 Proof Chain Certificate (0 custom axioms). -/
theorem proof_chain_complete :
    (h_aux 0 = 0) ∧
    (∀ x : ℝ, HasDerivAt h_aux ((1 + 2 * x) * Real.exp (-2 * x)) x) ∧
    (∀ x : ℝ, x > 0 → (1 + 2 * x) * Real.exp (-2 * x) > 0) ∧
    (∀ x : ℝ, x > 0 → h_aux x > 0) ∧
    (∀ x : ℝ, x > 0 → g_ratio x > 0) ∧
    (∀ ξ : ℝ, ξ > 0 → ξ ^ 2 ≤ 3 / 4 → ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      g_ratio (ξ * Real.sqrt (1 - y ^ 2)) ≠ y) ∧
    (∀ ξ : ℝ, ξ > 0 → ξ ^ 2 > 3 / 4 →
      ∃ y ∈ Set.Ioo (0 : ℝ) 1, g_ratio (ξ * Real.sqrt (1 - y ^ 2)) = y) :=
  ⟨h_aux_zero, h_aux_hasDerivAt, h_aux_deriv_pos, h_aux_pos, proposition1_g_pos,
   step_no_root_below_threshold, step_bound_state_exists⟩

/-! ## Exact Derivation of Eq. (6) from RadialDiracOn (DiracOperator.lean) -/

/-- Exact interior upper spinor on `0 < r < R` where `F(r) = π`: `sinh(κ r) / (κ r)`. -/
noncomputable def stepInteriorG (κ r : ℝ) : ℝ := Real.sinh (κ * r) / (κ * r)

/-- Exact interior lower spinor on `0 < r < R` where `F(r) = π`, fixed by Eq. (2a). -/
noncomputable def stepInteriorH (M ε κ r : ℝ) : ℝ :=
  ((κ * r * Real.cosh (κ * r) - Real.sinh (κ * r)) / (κ * r ^ 2)) / (ε - M)

/-- Exact exterior decaying upper spinor on `r > R` where `F(r) = 0`: `exp(-κ r) / (κ r)`. -/
noncomputable def stepExteriorG (κ r : ℝ) : ℝ := Real.exp (-κ * r) / (κ * r)

/-- Exact exterior decaying lower spinor on `r > R` where `F(r) = 0`, fixed by Eq. (2a). -/
noncomputable def stepExteriorH (M ε κ r : ℝ) : ℝ :=
  (-(1 + κ * r) * Real.exp (-κ * r) / (κ * r ^ 2)) / (ε + M)

private theorem hasDerivAt_sinh_mul (κ r : ℝ) :
    HasDerivAt (fun x => Real.sinh (κ * x)) (κ * Real.cosh (κ * r)) r := by
  have he1 : HasDerivAt (fun x : ℝ => Real.exp (κ * x)) (κ * Real.exp (κ * r)) r := by
    have h := ((hasDerivAt_id r).const_mul κ).exp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x; simp
    · simp [mul_comm]
  have he2 : HasDerivAt (fun x : ℝ => Real.exp (-κ * x)) ((-κ) * Real.exp (-κ * r)) r := by
    have h := ((hasDerivAt_id r).const_mul (-κ)).exp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x; simp
    · simp [mul_comm]
  have hdiff := (he1.sub he2).div_const (2 : ℝ)
  refine (hdiff.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with x
    dsimp [Pi.sub_apply]
    rw [Real.sinh_eq]
    congr 2; congr 1; ring
  · rw [Real.cosh_eq]
    have : -(κ * r) = -κ * r := by ring
    rw [this]; ring

private theorem hasDerivAt_cosh_mul (κ r : ℝ) :
    HasDerivAt (fun x => Real.cosh (κ * x)) (κ * Real.sinh (κ * r)) r := by
  have he1 : HasDerivAt (fun x : ℝ => Real.exp (κ * x)) (κ * Real.exp (κ * r)) r := by
    have h := ((hasDerivAt_id r).const_mul κ).exp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x; simp
    · simp [mul_comm]
  have he2 : HasDerivAt (fun x : ℝ => Real.exp (-κ * x)) ((-κ) * Real.exp (-κ * r)) r := by
    have h := ((hasDerivAt_id r).const_mul (-κ)).exp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x; simp
    · simp [mul_comm]
  have hsum := (he1.add he2).div_const (2 : ℝ)
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with x
    dsimp [Pi.add_apply]
    rw [Real.cosh_eq]
    congr 2; congr 1; ring
  · rw [Real.sinh_eq]
    have : -(κ * r) = -κ * r := by ring
    rw [this]; ring

/-- Interior spinor `(stepInteriorG, stepInteriorH)` satisfies Eqs. `(2a)-(2b)` (`RadialDiracOn`)
    for `F ≡ π` on all `r > 0` when `κ^2 = M^2 - ε^2` and `0 < ε < M`. -/
noncomputable def stepInterior_solves_ode (M ε κ : ℝ)
    (hκ : κ > 0) (hε_lt : ε < M) (hκ_sq : κ ^ 2 = M ^ 2 - ε ^ 2) :
    RadialDiracOn M (fun _ => Real.pi) ε (Set.Ioi 0) where
  g := stepInteriorG κ
  h := stepInteriorH M ε κ
  eq_g := fun r hr => by
    have hkr_ne : κ * r ≠ 0 := ne_of_gt (mul_pos hκ hr)
    have hden : HasDerivAt (fun x : ℝ => κ * x) κ r := by
      simpa using (hasDerivAt_id r).const_mul κ
    have hq := (hasDerivAt_sinh_mul κ r).div hden hkr_ne
    refine (hq.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x; rfl
    · have hκ0 : κ ≠ 0 := ne_of_gt hκ
      have hr0 : r ≠ 0 := ne_of_gt hr
      have hem : ε - M ≠ 0 := sub_ne_zero.mpr (ne_of_lt hε_lt)
      simp only [stepInteriorH, stepInteriorG, Real.cos_pi, Real.sin_pi]
      field_simp [hκ0, hr0, hem]
      ring
  eq_h := fun r hr => by
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    have hem : ε - M ≠ 0 := sub_ne_zero.mpr (ne_of_lt hε_lt)
    have hkr2_ne : κ * r ^ 2 ≠ 0 := mul_ne_zero hκ0 (pow_ne_zero 2 hr0)
    have ht1 : HasDerivAt (fun x : ℝ => κ * x * Real.cosh (κ * x))
        (κ * Real.cosh (κ * r) + κ * r * (κ * Real.sinh (κ * r))) r := by
      have hm := ((hasDerivAt_id r).const_mul κ).mul (hasDerivAt_cosh_mul κ r)
      refine (hm.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with x; simp
      · simp
    have hnum := ht1.sub (hasDerivAt_sinh_mul κ r)
    have hden : HasDerivAt (fun x : ℝ => κ * x ^ 2) (κ * (2 * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_mul κ
    have hq := (hnum.div hden hkr2_ne).div_const (ε - M)
    refine (hq.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x; rfl
    · simp only [stepInteriorG, stepInteriorH, Real.cos_pi, Real.sin_pi, Pi.sub_apply]
      norm_num
      field_simp [hκ0, hr0, hem]
      linear_combination r ^ 2 * Real.sinh (κ * r) * hκ_sq

/-- Exterior decaying spinor `(stepExteriorG, stepExteriorH)` satisfies Eqs. `(2a)-(2b)` (`RadialDiracOn`)
    for `F ≡ 0` on all `r > 0` when `κ^2 = M^2 - ε^2` and `0 < ε < M`. -/
noncomputable def stepExterior_solves_ode (M ε κ : ℝ)
    (hM : M > 0) (hε_pos : ε > 0) (hκ : κ > 0) (hκ_sq : κ ^ 2 = M ^ 2 - ε ^ 2) :
    RadialDiracOn M (fun _ => 0) ε (Set.Ioi 0) where
  g := stepExteriorG κ
  h := stepExteriorH M ε κ
  eq_g := fun r hr => by
    have hkr_ne : κ * r ≠ 0 := ne_of_gt (mul_pos hκ hr)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-κ * x)) ((-κ) * Real.exp (-κ * r)) r := by
      have h := ((hasDerivAt_id r).const_mul (-κ)).exp
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with x; simp
      · simp [mul_comm]
    have hden : HasDerivAt (fun x : ℝ => κ * x) κ r := by
      simpa using (hasDerivAt_id r).const_mul κ
    have hq := hexp.div hden hkr_ne
    refine (hq.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x; rfl
    · have hκ0 : κ ≠ 0 := ne_of_gt hκ
      have hr0 : r ≠ 0 := ne_of_gt hr
      have hep : ε + M ≠ 0 := ne_of_gt (add_pos hε_pos hM)
      simp only [stepExteriorH, stepExteriorG, Real.cos_zero, Real.sin_zero]
      field_simp [hκ0, hr0, hep]
      ring
  eq_h := fun r hr => by
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hκ0 : κ ≠ 0 := ne_of_gt hκ
    have hep : ε + M ≠ 0 := ne_of_gt (add_pos hε_pos hM)
    have hkr2_ne : κ * r ^ 2 ≠ 0 := mul_ne_zero hκ0 (pow_ne_zero 2 hr0)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-κ * x)) ((-κ) * Real.exp (-κ * r)) r := by
      have h := ((hasDerivAt_id r).const_mul (-κ)).exp
      refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with x; simp
      · simp [mul_comm]
    have hpref : HasDerivAt (fun x : ℝ => -(1 + κ * x)) (-κ) r := by
      have ha := (hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id r).const_mul κ)
      refine (ha.neg.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with x; simp
      · ring
    have hnum := hpref.mul hexp
    have hden : HasDerivAt (fun x : ℝ => κ * x ^ 2) (κ * (2 * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).const_mul κ
    have hq := (hnum.div hden hkr2_ne).div_const (ε + M)
    refine (hq.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with x; rfl
    · simp only [stepExteriorG, stepExteriorH, Real.cos_zero, Real.sin_zero, Pi.mul_apply]
      norm_num
      field_simp [hκ0, hr0, hep]
      ring_nf
      rw [hκ_sq]
      ring

/-- **Exact Matching Derivation of Eq. (6)**:
    Continuity of the spinor ratio `h / g` across the step boundary `r = R`
    between the interior (`F = π`) and exterior (`F = 0`) Dirac ODE branches
    holds if and only if `y = g_ratio (κ * R)`, where `y = ε / M`. -/
theorem step_matching_equiv_g_ratio (M ε κ R : ℝ)
    (hM : M > 0) (hε_pos : ε > 0) (hε_lt : ε < M) (hκ : κ > 0) (hR : R > 0) :
    stepInteriorH M ε κ R / stepInteriorG κ R =
      stepExteriorH M ε κ R / stepExteriorG κ R ↔
    ε / M = g_ratio (κ * R) := by
  set x := κ * R
  have hx : x > 0 := mul_pos hκ hR
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hem : ε - M ≠ 0 := sub_ne_zero.mpr (ne_of_lt hε_lt)
  have hep : ε + M ≠ 0 := ne_of_gt (add_pos hε_pos hM)
  have hexp_pos : Real.exp (-2 * x) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hexp_x_ne : Real.exp x ≠ 0 := Real.exp_ne_zero _
  have hexp_neg_ne : Real.exp (-x) ≠ 0 := Real.exp_ne_zero _
  have h1e_pos : 0 < 1 - Real.exp (-2 * x) := by linarith
  have h1e_ne : 1 - Real.exp (-2 * x) ≠ 0 := ne_of_gt h1e_pos
  have hsinh_eq' : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := Real.sinh_eq x
  have hcosh_eq' : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := Real.cosh_eq x
  have hexp_link : Real.exp (-x) = Real.exp x * Real.exp (-2 * x) := by
    rw [← Real.exp_add]; ring_nf
  have hx_def : κ * R = x := rfl
  have hx_neg : -κ * R = -x := by ring
  have hsinh_x_ne : Real.sinh x ≠ 0 := by
    rw [hsinh_eq', hexp_link]
    intro h0
    have : Real.exp x * (1 - Real.exp (-2 * x)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> contradiction
  have hint_g_ne : stepInteriorG κ R ≠ 0 := by
    simp only [stepInteriorG, hx_def]
    exact div_ne_zero hsinh_x_ne hx0
  have hext_g_ne : stepExteriorG κ R ≠ 0 := by
    simp only [stepExteriorG, hx_def, hx_neg]
    exact div_ne_zero hexp_neg_ne hx0
  have h_int : stepInteriorH M ε κ R / stepInteriorG κ R =
      (x * (1 + Real.exp (-2 * x)) - (1 - Real.exp (-2 * x))) /
        (R * (ε - M) * (1 - Real.exp (-2 * x))) := by
    simp only [stepInteriorH, stepInteriorG, hx_def]
    have hden : R * (ε - M) * (1 - Real.exp (-2 * x)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hR0 hem) h1e_ne
    rw [div_eq_div_iff (div_ne_zero hsinh_x_ne hx0) hden, hsinh_eq', hcosh_eq', hexp_link]
    have hxR : κ * R ^ 2 = x * R := by dsimp [x]; ring
    rw [hxR]
    field_simp [hR0, hx0, hem, hexp_x_ne, h1e_ne]
  have h_ext : stepExteriorH M ε κ R / stepExteriorG κ R =
      -(1 + x) / (R * (ε + M)) := by
    simp only [stepExteriorH, stepExteriorG, hx_def, hx_neg]
    have hden : R * (ε + M) ≠ 0 := mul_ne_zero hR0 hep
    rw [div_eq_div_iff (div_ne_zero hexp_neg_ne hx0) hden]
    have hxR : κ * R ^ 2 = x * R := by dsimp [x]; ring
    rw [hxR]
    field_simp [hR0, hx0, hep, hexp_neg_ne]
  rw [h_int, h_ext]
  simp only [g_ratio, h_aux]
  have hd1 : R * (ε - M) * (1 - Real.exp (-2 * x)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR0 hem) h1e_ne
  have hd2 : R * (ε + M) ≠ 0 := mul_ne_zero hR0 hep
  rw [div_eq_div_iff hd1 hd2, div_eq_div_iff hM0 hx0]
  have h2R0 : (2 : ℝ) * R ≠ 0 := mul_ne_zero two_ne_zero hR0
  constructor
  · intro hmatch
    apply mul_left_cancel₀ h2R0
    linear_combination hmatch
  · intro hy
    calc
      (x * (1 + Real.exp (-2 * x)) - (1 - Real.exp (-2 * x))) * (R * (ε + M))
          = -(1 + x) * (R * (ε - M) * (1 - Real.exp (-2 * x))) +
              2 * R * (ε * x - M * (1 - (1 + x) * Real.exp (-2 * x))) := by ring
      _ = -(1 + x) * (R * (ε - M) * (1 - Real.exp (-2 * x))) := by
            rw [hy]; ring

end SpectralGap
