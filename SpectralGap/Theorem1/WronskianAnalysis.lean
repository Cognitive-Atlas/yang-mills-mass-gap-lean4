/-
  **WronskianAnalysis.lean**

  Genuine Abel Wronskian Conservation & Asymptotic ODE Formalization
  (Zero custom axioms — verified solely against Lean core + Mathlib).

  Mathematical content (Main text, §2.1–§2.3):
  ──────────────────────────────────────────────
  For the Hermitian B(-1,+1) radial Dirac system (DiracOperator.lean):
    g' = (ε + M_q cos F) h - M_q sin F · g
    h' = -(ε - M_q cos F) g + M_q sin F · h - 2h/r

  Two key analytical results proved without constant-background approximations:

  1. **Exact Abel Wronskian Conservation** (`abel_wronskian_hasDerivAt_zero`,
     `abel_wronskian_constant`):
     For ANY two solutions (g₁, h₁) and (g₂, h₂) of the full nonlinear-background
     coupled system `RadialDiracSolution Mq prof ε`, the radial Wronskian
       W_abel(r) = r² (g₁(r) h₂(r) - g₂(r) h₁(r))
     satisfies d/dr W_abel(r) = 0 identically for all r > 0 (the ±M_q sin F terms
     cancel by Hermiticity of B(-1,+1), and the 2h/r centrifugal term cancels against
     d(r²)/dr = 2r). Hence W_abel(r) is strictly constant on (0, ∞): if non-zero
     at any point (e.g., as r → 0⁺ from regular/irregular Frobenius series), the two
     solutions remain linearly independent for all r > 0.

  2. **Asymptotic Exponential ODE & Weyl-Titchmarsh Limits**:
     At ε = 0, r → ∞ (F → 0), the two independent asymptotic branches
       g₁(r) = e^{-M_q r} / r   (L² decaying)
       g₂(r) = e^{+M_q r} / r   (explosive, non-L²)
     rigorously satisfy (r g_k)'' = M_q² (r g_k) on r > 0 (`asymptotic1_radial_ode`,
     `asymptotic2_radial_ode`), with r g₁(r) → 0 and r g₂(r) → +∞ as r → +∞.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order
import SpectralGap.Theorem1.DiracOperator

set_option autoImplicit false

open Filter

namespace SpectralGap

/-! ## Exact Abel Wronskian for the Hermitian B(-1,+1) Radial Dirac System -/

/-- The weighted radial Wronskian W_abel(r) = r² (g₁(r) h₂(r) - g₂(r) h₁(r))
    (= u₁(r) v₂(r) - u₂(r) v₁(r) for u = rg, v = rh). -/
noncomputable def abelWronskian
    {Mq : ConstituentMass} {prof : HedgehogProfile} {ε : ℝ}
    (sol₁ sol₂ : RadialDiracSolution Mq prof ε) (r : ℝ) : ℝ :=
  r ^ 2 * (sol₁.g r * sol₂.h r - sol₂.g r * sol₁.h r)

/-- **Abel's Identity (Derivative Vanishing)**:
    For any two `RadialDiracSolution`s of the Hermitian `B(-1,+1)` coupled ODE on `r > 0`,
    `d/dr [r² (g₁ h₂ - g₂ h₁)] = 0` identically. -/
theorem abel_wronskian_hasDerivAt_zero
    {Mq : ConstituentMass} {prof : HedgehogProfile} {ε : ℝ}
    (sol₁ sol₂ : RadialDiracSolution Mq prof ε)
    (r : ℝ) (hr : r > 0) :
    HasDerivAt (abelWronskian sol₁ sol₂) 0 r := by
  have hg1 : HasDerivAt sol₁.g (deriv sol₁.g r) r := (sol₁.g_diff r).hasDerivAt
  have hh1 : HasDerivAt sol₁.h (deriv sol₁.h r) r := (sol₁.h_diff r).hasDerivAt
  have hg2 : HasDerivAt sol₂.g (deriv sol₂.g r) r := (sol₂.g_diff r).hasDerivAt
  have hh2 : HasDerivAt sol₂.h (deriv sol₂.h r) r := (sol₂.h_diff r).hasDerivAt
  have hw_inner := (hg1.mul hh2).sub (hg2.mul hh1)
  have hw := (hasDerivAt_pow 2 r).mul hw_inner
  refine (hw.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with y; rfl
  · rw [sol₁.eq_g r hr, sol₁.eq_h r hr, sol₂.eq_g r hr, sol₂.eq_h r hr]
    simp only [Pi.sub_apply, Pi.mul_apply]
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp [hrne]
    ring

/-- **Exact Conservation on (0, ∞)**:
    For any `0 < r₁ ≤ r₂`, `W_abel(r₂) = W_abel(r₁)`. -/
theorem abel_wronskian_constant
    {Mq : ConstituentMass} {prof : HedgehogProfile} {ε : ℝ}
    (sol₁ sol₂ : RadialDiracSolution Mq prof ε)
    (r₁ r₂ : ℝ) (hr₁ : r₁ > 0) (hle : r₁ ≤ r₂) :
    abelWronskian sol₁ sol₂ r₂ = abelWronskian sol₁ sol₂ r₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have h_cont : ContinuousOn (abelWronskian sol₁ sol₂) (Set.Icc r₁ r₂) := by
      unfold abelWronskian
      have hc := (continuous_pow 2).mul
        ((sol₁.g_diff.continuous.mul sol₂.h_diff.continuous).sub
         (sol₂.g_diff.continuous.mul sol₁.h_diff.continuous))
      exact hc.continuousOn
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (abelWronskian sol₁ sol₂) (fun _ => 0)
      hlt h_cont (fun y hy => abel_wronskian_hasDerivAt_zero sol₁ sol₂ y (lt_of_lt_of_le hr₁ hy.1.le))
    have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc_eq.symm).resolve_right hsub)

/-- **Non-Vanishing Propagates**:
    If `W_abel(r₀) ≠ 0` at any `r₀ > 0`, then `W_abel(r) ≠ 0` for all `r > 0`. -/
theorem abel_wronskian_nonvanishing
    {Mq : ConstituentMass} {prof : HedgehogProfile} {ε : ℝ}
    (sol₁ sol₂ : RadialDiracSolution Mq prof ε)
    (r₀ : ℝ) (hr₀ : r₀ > 0) (hW0 : abelWronskian sol₁ sol₂ r₀ ≠ 0) :
    ∀ r : ℝ, r > 0 → abelWronskian sol₁ sol₂ r ≠ 0 := by
  intro r hr
  rcases le_total r₀ r with hle | hge
  · rw [abel_wronskian_constant sol₁ sol₂ r₀ r hr₀ hle]; exact hW0
  · rw [abel_wronskian_constant sol₁ sol₂ r r₀ hr hge] at hW0; exact hW0

/-! ## Asymptotic radial equation at ε = 0 -/

/-- Data for the asymptotic ε = 0 radial Dirac system as r → ∞ (F(r) → 0). -/
structure AsymptoticODE where
  /-- The constituent quark mass (positive). -/
  Mq : ℝ
  Mq_pos : Mq > 0

/-- Decaying asymptotic branch g₁(r) = e^{-M_q r} / r (L²-integrable at ∞). -/
noncomputable def asymptoticSolution1 (ode : AsymptoticODE) (r : ℝ) : ℝ :=
  Real.exp (-ode.Mq * r) / r

/-- Explosive asymptotic branch g₂(r) = e^{+M_q r} / r (non-L² at ∞). -/
noncomputable def asymptoticSolution2 (ode : AsymptoticODE) (r : ℝ) : ℝ :=
  Real.exp (ode.Mq * r) / r

/-- On `r > 0`, `r * g₁(r) = e^{-M_q r}` satisfies `(r g₁)' = -M_q (r g₁)` and `(r g₁)'' = M_q² (r g₁)`. -/
theorem asymptotic1_radial_ode (ode : AsymptoticODE) (r : ℝ) (hr : r > 0) :
    HasDerivAt (fun x => x * asymptoticSolution1 ode x) (-ode.Mq * (r * asymptoticSolution1 ode r)) r ∧
    HasDerivAt (fun x => -ode.Mq * (x * asymptoticSolution1 ode x)) (ode.Mq ^ 2 * (r * asymptoticSolution1 ode r)) r := by
  have heq : ∀ x : ℝ, x > 0 → x * asymptoticSolution1 ode x = Real.exp (-ode.Mq * x) := by
    intro x hx; unfold asymptoticSolution1; field_simp [ne_of_gt hx]
  have hd_exp : HasDerivAt (fun x => Real.exp (-ode.Mq * x)) (-ode.Mq * Real.exp (-ode.Mq * r)) r := by
    have h := ((hasDerivAt_id r).const_mul (-ode.Mq)).exp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp [mul_comm]
    · simp only [id]; ring
  have hev : (fun x => x * asymptoticSolution1 ode x) =ᶠ[nhds r] (fun x => Real.exp (-ode.Mq * x)) := by
    filter_upwards [eventually_gt_nhds hr] with x hx; exact heq x hx
  have hd1 : HasDerivAt (fun x => x * asymptoticSolution1 ode x) (-ode.Mq * (r * asymptoticSolution1 ode r)) r := by
    refine (hd_exp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [heq r hr]
  have hd2_exp : HasDerivAt (fun x => -ode.Mq * Real.exp (-ode.Mq * x))
      (ode.Mq ^ 2 * Real.exp (-ode.Mq * r)) r := by
    have h := hd_exp.const_mul (-ode.Mq)
    refine h.congr_deriv ?_
    ring
  have hev2 : (fun x => -ode.Mq * (x * asymptoticSolution1 ode x)) =ᶠ[nhds r]
      (fun x => -ode.Mq * Real.exp (-ode.Mq * x)) := by
    filter_upwards [eventually_gt_nhds hr] with x hx; rw [heq x hx]
  have hd2 : HasDerivAt (fun x => -ode.Mq * (x * asymptoticSolution1 ode x))
      (ode.Mq ^ 2 * (r * asymptoticSolution1 ode r)) r := by
    refine (hd2_exp.congr_of_eventuallyEq hev2).congr_deriv ?_
    rw [heq r hr]
  exact ⟨hd1, hd2⟩

/-- On `r > 0`, `r * g₂(r) = e^{+M_q r}` satisfies `(r g₂)' = M_q (r g₂)` and `(r g₂)'' = M_q² (r g₂)`. -/
theorem asymptotic2_radial_ode (ode : AsymptoticODE) (r : ℝ) (hr : r > 0) :
    HasDerivAt (fun x => x * asymptoticSolution2 ode x) (ode.Mq * (r * asymptoticSolution2 ode r)) r ∧
    HasDerivAt (fun x => ode.Mq * (x * asymptoticSolution2 ode x)) (ode.Mq ^ 2 * (r * asymptoticSolution2 ode r)) r := by
  have heq : ∀ x : ℝ, x > 0 → x * asymptoticSolution2 ode x = Real.exp (ode.Mq * x) := by
    intro x hx; unfold asymptoticSolution2; field_simp [ne_of_gt hx]
  have hd_exp : HasDerivAt (fun x => Real.exp (ode.Mq * x)) (ode.Mq * Real.exp (ode.Mq * r)) r := by
    have h := ((hasDerivAt_id r).const_mul ode.Mq).exp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y; simp [mul_comm]
    · simp only [id]; ring
  have hev : (fun x => x * asymptoticSolution2 ode x) =ᶠ[nhds r] (fun x => Real.exp (ode.Mq * x)) := by
    filter_upwards [eventually_gt_nhds hr] with x hx; exact heq x hx
  have hd1 : HasDerivAt (fun x => x * asymptoticSolution2 ode x) (ode.Mq * (r * asymptoticSolution2 ode r)) r := by
    refine (hd_exp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [heq r hr]
  have hd2_exp : HasDerivAt (fun x => ode.Mq * Real.exp (ode.Mq * x))
      (ode.Mq ^ 2 * Real.exp (ode.Mq * r)) r := by
    have h := hd_exp.const_mul ode.Mq
    refine h.congr_deriv ?_
    ring
  have hev2 : (fun x => ode.Mq * (x * asymptoticSolution2 ode x)) =ᶠ[nhds r]
      (fun x => ode.Mq * Real.exp (ode.Mq * x)) := by
    filter_upwards [eventually_gt_nhds hr] with x hx; rw [heq x hx]
  have hd2 : HasDerivAt (fun x => ode.Mq * (x * asymptoticSolution2 ode x))
      (ode.Mq ^ 2 * (r * asymptoticSolution2 ode r)) r := by
    refine (hd2_exp.congr_of_eventuallyEq hev2).congr_deriv ?_
    rw [heq r hr]
  exact ⟨hd1, hd2⟩

/-- Decaying asymptotic branch vanishes exponentially as r → +∞. -/
theorem asymptotic1_decay (ode : AsymptoticODE) :
    Tendsto (fun r => r * asymptoticSolution1 ode r) atTop (nhds 0) := by
  have heq : (fun r => r * asymptoticSolution1 ode r) =ᶠ[atTop] (fun r => Real.exp (-ode.Mq * r)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold asymptoticSolution1; field_simp [ne_of_gt hr]
  rw [tendsto_congr' heq]
  have hm : Tendsto (fun r : ℝ => -ode.Mq * r) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (by linarith [ode.Mq_pos]))
  exact Real.tendsto_exp_atBot.comp hm

/-- Explosive asymptotic branch diverges to +∞ (not L²) as r → +∞. -/
theorem asymptotic2_explosive (ode : AsymptoticODE) :
    Tendsto (fun r => r * asymptoticSolution2 ode r) atTop atTop := by
  have heq : (fun r => r * asymptoticSolution2 ode r) =ᶠ[atTop] (fun r => Real.exp (ode.Mq * r)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold asymptoticSolution2; field_simp [ne_of_gt hr]
  rw [tendsto_congr' heq]
  have hp : Tendsto (fun r : ℝ => ode.Mq * r) atTop atTop :=
    tendsto_id.const_mul_atTop ode.Mq_pos
  exact Real.tendsto_exp_atTop.comp hp

end SpectralGap
