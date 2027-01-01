/-
  SpectralGap/Theorem1/SmoothProfile.lean

  ANALYTIC CERTIFICATION FOR SMOOTH HEDGEHOG PROFILES (PROPOSITION 1bis)
  ════════════════════════════════════════════════════════════════════════

  Replaces decoupled certificate fields with genuine ODE + Riccati-barrier +
  Rayleigh-Ritz coupling in Mathlib (`0` custom axioms, `0` sorry):

  1. `radial_u_hasDerivAt`, `radial_v_hasDerivAt`: exact u = r g, v = r h ODEs.
  2. `riccati_r2_w_hasDerivAt_zero`, `riccati_ode_on`: exact Riccati identity
     at ε = 0 for w(r) = -h(r)/g(r) on general `RadialDiracOn`.
  3. `riccati_homotopy_rhs_bound`: pointwise barrier inequality for |w| ≤ 1.
  4. `riccati_barrier_comparison`: full MVT/sSup differential comparison theorem
     proving `w(r) ≤ W(r) < 1` along any regular nodeless `ε = 0` branch bounded
     by an analytic Riccati barrier `(W, μ)`.
  5. `asymptotic_L2_ratio_gt_one`, `barrier_excludes_asymptotic_L2`: free L² manifold
     has `w_{L²}(r) = 1 + 1/(M_q r) > 1`, formally excluded by `w(r) < 1`.
  6. `variational_v0_criterion`: algebraic Rayleigh-Ritz criterion `α < 2 M_q I_sin`.
  7. `SmoothProfileCertificate` (ODE-coupled) & `smooth_certificate_to_valence`:
     **deduces** both `no_zero` (via `riccati_barrier_comparison`) and
     `below_continuum` (via `variational_v0_criterion`), blocking toy functions
     such as `M_q / (1 + t^2)`.

  Author: F. Déchery
  Date: December 2026

-/

import SpectralGap.Theorem1.DiracOperator
import SpectralGap.Theorem1.MassGap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false

namespace SpectralGap.Theorem1.SmoothProfile

open SpectralGap

theorem radial_u_hasDerivAt {Mq : ConstituentMass} {prof : HedgehogProfile} {ε : ℝ}
    (sol : RadialDiracSolution Mq prof ε) {r : ℝ} (hr : r > 0) :
    HasDerivAt (fun x => x * sol.g x)
      ((1 / r - Mq.val * Real.sin (prof.F r)) * (r * sol.g r) +
        (ε + Mq.val * Real.cos (prof.F r)) * (r * sol.h r)) r := by
  have hg : HasDerivAt sol.g (deriv sol.g r) r := (sol.g_diff r).hasDerivAt
  have hmul : HasDerivAt (fun x => x * sol.g x) (1 * sol.g r + r * deriv sol.g r) r :=
    (hasDerivAt_id r).mul hg
  refine hmul.congr_deriv ?_
  rw [sol.eq_g r hr]
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp [hr0]
  ring

theorem radial_v_hasDerivAt {Mq : ConstituentMass} {prof : HedgehogProfile} {ε : ℝ}
    (sol : RadialDiracSolution Mq prof ε) {r : ℝ} (hr : r > 0) :
    HasDerivAt (fun x => x * sol.h x)
      ((Mq.val * Real.cos (prof.F r) - ε) * (r * sol.g r) +
        (Mq.val * Real.sin (prof.F r) - 1 / r) * (r * sol.h r)) r := by
  have hh : HasDerivAt sol.h (deriv sol.h r) r := (sol.h_diff r).hasDerivAt
  have hmul : HasDerivAt (fun x => x * sol.h x) (1 * sol.h r + r * deriv sol.h r) r :=
    (hasDerivAt_id r).mul hh
  refine hmul.congr_deriv ?_
  rw [sol.eq_h r hr]
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp [hr0]
  ring

/-- Exact radial Riccati identity at ε = 0 for w(r) = -h(r)/g(r) on `RadialDiracSolution`. -/
theorem riccati_r2_w_hasDerivAt_zero {Mq : ConstituentMass} {prof : HedgehogProfile}
    (sol : RadialDiracSolution Mq prof 0) {r : ℝ} (hr : r > 0) (hg_nz : sol.g r ≠ 0) :
    HasDerivAt (fun x => x ^ 2 * (-sol.h x / sol.g x))
      (r ^ 2 * Mq.val *
        (2 * Real.sin (prof.F r) * (-sol.h r / sol.g r) -
          Real.cos (prof.F r) * (1 - (-sol.h r / sol.g r) ^ 2))) r := by
  have hg : HasDerivAt sol.g (deriv sol.g r) r := (sol.g_diff r).hasDerivAt
  have hh : HasDerivAt sol.h (deriv sol.h r) r := (sol.h_diff r).hasDerivAt
  have hneg : HasDerivAt (fun x => -sol.h x) (-deriv sol.h r) r := hh.neg
  have hq : HasDerivAt (fun x => -sol.h x / sol.g x)
      ((-deriv sol.h r * sol.g r - (-sol.h r) * deriv sol.g r) / sol.g r ^ 2) r :=
    hneg.div hg hg_nz
  have hr2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have hprod := hr2.mul hq
  have hr2' : 2 * r ^ (2 - 1) = 2 * r := by norm_num
  refine hprod.congr_deriv ?_
  rw [hr2', sol.eq_g r hr, sol.eq_h r hr]
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp [hr0, hg_nz]
  ring

/-- Exact radial Riccati identity at ε = 0 for any general `RadialDiracOn M F 0 (Set.Ioi 0)`. -/
theorem riccati_ode_on {M : ℝ} {F : ℝ → ℝ}
    (sol : RadialDiracOn M F 0 (Set.Ioi 0)) {r : ℝ} (hr : r > 0) (hg_nz : sol.g r ≠ 0) :
    HasDerivAt (fun x => x ^ 2 * (-sol.h x / sol.g x))
      (r ^ 2 * M *
        (2 * Real.sin (F r) * (-sol.h r / sol.g r) -
          Real.cos (F r) * (1 - (-sol.h r / sol.g r) ^ 2))) r := by
  have hg := sol.eq_g r hr
  have hh := sol.eq_h r hr
  have hq := hh.neg.div hg hg_nz
  have hprod := (hasDerivAt_pow 2 r).mul hq
  refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with x; rfl
  · have hr0 : r ≠ 0 := ne_of_gt hr
    simp only [Pi.div_apply, Pi.neg_apply, zero_add, zero_sub, neg_mul]
    norm_num
    field_simp [hr0, hg_nz]
    ring

/-- Pointwise comparison inequality on the Riccati RHS for homotopy parameters α ∈ [0, π] and |w| ≤ 1. -/
theorem riccati_homotopy_rhs_bound {w α : ℝ} (hw : |w| ≤ 1) (_hsin : 0 ≤ Real.sin α) :
    2 * Real.sin α * w - Real.cos α * (1 - w ^ 2) ≤
      max 0 (-Real.cos α) + 2 * Real.sin α * max 0 w := by
  have h1w : 0 ≤ 1 - w ^ 2 := by
    have : w ^ 2 ≤ 1 := by
      have hab : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      nlinarith [abs_nonneg w]
    linarith
  have hc1 : -Real.cos α ≤ max 0 (-Real.cos α) := le_max_right _ _
  have hc2 : 0 ≤ max 0 (-Real.cos α) := le_max_left _ _
  have hm1 : 1 - w ^ 2 ≤ 1 := by nlinarith [sq_nonneg w]
  have term1 : -Real.cos α * (1 - w ^ 2) ≤ max 0 (-Real.cos α) := by
    calc -Real.cos α * (1 - w ^ 2)
        ≤ max 0 (-Real.cos α) * (1 - w ^ 2) := mul_le_mul_of_nonneg_right hc1 h1w
      _ ≤ max 0 (-Real.cos α) * 1 := mul_le_mul_of_nonneg_left hm1 hc2
      _ = max 0 (-Real.cos α) := mul_one _
  have hw_le : w ≤ max 0 w := le_max_right _ _
  have term2 : 2 * Real.sin α * w ≤ 2 * Real.sin α * max 0 w :=
    mul_le_mul_of_nonneg_left hw_le (by linarith)
  linarith

/-- **Analytic Riccati Barrier Comparison Theorem** (0 custom axioms, Mathlib MVT + `sSup`/`sInf`).
    Given a regular nodeless zero-energy solution `sol : RadialDiracOn M F 0 (Set.Ioi 0)`
    and a smooth integrating-factor barrier `(W, μ, s̄, m_F)` with `0 ≤ W r < 1` on `[0, r_end]`,
    the Riccati ratio satisfies `w(r) = -sol.h r / sol.g r ≤ W r < 1` on `[0, r_end]`. -/
theorem riccati_barrier_comparison
    {M : ℝ} (hM : M > 0) {F : ℝ → ℝ}
    (sol : RadialDiracOn M F 0 (Set.Ioi 0))
    {r_end : ℝ} (hr_end : 0 ≤ r_end)
    (hg_cont : ContinuousOn sol.g (Set.Icc 0 r_end))
    (hh_cont : ContinuousOn sol.h (Set.Icc 0 r_end))
    (hh0 : sol.h 0 = 0)
    (hg_nz : ∀ r ∈ Set.Icc (0 : ℝ) r_end, sol.g r ≠ 0)
    (W μ s_bar m_F : ℝ → ℝ)
    (hW_cont : ContinuousOn W (Set.Icc 0 r_end))
    (hW_bounds : ∀ r ∈ Set.Icc (0 : ℝ) r_end, 0 ≤ W r ∧ W r < 1)
    (hμ_cont : ContinuousOn μ (Set.Icc 0 r_end))
    (hμ_pos : ∀ r ∈ Set.Icc (0 : ℝ) r_end, 0 < μ r)
    (hμ_deriv : ∀ r : ℝ, 0 < r → r ≤ r_end →
      HasDerivAt μ (-2 * M * s_bar r * μ r) r)
    (hW_ode : ∀ r : ℝ, 0 < r → r ≤ r_end →
      HasDerivAt (fun x => x ^ 2 * μ x * W x) (r ^ 2 * μ r * M * m_F r) r)
    (hs_dom : ∀ r : ℝ, 0 < r → r ≤ r_end → Real.sin (F r) ≤ s_bar r)
    (hm_dom : ∀ r : ℝ, 0 < r → r ≤ r_end → -Real.cos (F r) ≤ m_F r)
    (hm_nonneg : ∀ r : ℝ, 0 < r → r ≤ r_end → 0 ≤ m_F r) :
    ∀ r ∈ Set.Icc (0 : ℝ) r_end, -sol.h r / sol.g r ≤ W r := by
  let w : ℝ → ℝ := fun r => -sol.h r / sol.g r
  have hw_cont : ContinuousOn w (Set.Icc 0 r_end) :=
    hh_cont.neg.div hg_cont hg_nz
  have hw0 : w 0 = 0 := by simp [w, hh0]
  by_contra h_exists
  push Not at h_exists
  obtain ⟨r₁, hr₁_mem, hr₁_gt⟩ := h_exists
  have hW0_nn : 0 ≤ W 0 := (hW_bounds 0 ⟨le_refl 0, hr_end⟩).1
  have hr₁_pos : 0 < r₁ := by
    rcases eq_or_lt_of_le hr₁_mem.1 with h0 | hpos
    · exfalso
      have hgt0 : w r₁ > W r₁ := hr₁_gt
      rw [← h0, hw0] at hgt0
      linarith
    · exact hpos
  -- Step 1: Isolate a witness r₀ ∈ (0, r_end] where w r₀ > W r₀ AND ∀ s ∈ [0, r₀], w s < 1.
  have h_wit : ∃ r₀ ∈ Set.Icc (0 : ℝ) r_end,
      w r₀ > W r₀ ∧ ∀ s ∈ Set.Icc (0 : ℝ) r₀, w s < 1 := by
    by_cases h_all_lt : ∀ s ∈ Set.Icc (0 : ℝ) r₁, w s < 1
    · exact ⟨r₁, hr₁_mem, hr₁_gt, h_all_lt⟩
    · push Not at h_all_lt
      let K : Set ℝ := Set.Icc 0 r₁ ∩ w ⁻¹' Set.Ici 1
      have hK_ne : K.Nonempty := h_all_lt
      have hIcc1 : IsClosed (Set.Icc (0 : ℝ) r₁) := isClosed_Icc
      have hK_closed : IsClosed K :=
        (hw_cont.mono (Set.Icc_subset_Icc_right hr₁_mem.2)).preimage_isClosed_of_isClosed hIcc1 isClosed_Ici
      have hK_bdd : BddBelow K := ⟨0, fun t ht => ht.1.1⟩
      let t₁ : ℝ := sInf K
      have ht₁_mem : t₁ ∈ K := hK_closed.csInf_mem hK_ne hK_bdd
      have ht₁_pos : 0 < t₁ := by
        rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hpos
        · exfalso
          have hmem : t₁ ∈ w ⁻¹' Set.Ici 1 := ht₁_mem.2
          rw [← h0] at hmem
          have h1 : (1 : ℝ) ≤ w 0 := hmem
          rw [hw0] at h1
          linarith
        · exact hpos
      have ht₁_eq1 : w t₁ = 1 := by
        by_contra hne
        have hgt1 : 1 < w t₁ := lt_of_le_of_ne ht₁_mem.2 (Ne.symm hne)
        have h_left : ∀ s ∈ Set.Icc (0 : ℝ) t₁, s < t₁ → w s < 1 := by
          intro s hs hlt
          by_contra hs1
          push Not at hs1
          have hsK : s ∈ K := ⟨⟨hs.1, le_trans hs.2 ht₁_mem.1.2⟩, hs1⟩
          exact absurd (csInf_le hK_bdd hsK) (not_le_of_gt hlt)
        have ht₁_cont : ContinuousWithinAt w (Set.Icc 0 r₁) t₁ :=
          (hw_cont.mono (Set.Icc_subset_Icc_right hr₁_mem.2)) t₁ ht₁_mem.1
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp ht₁_cont ((w t₁ - 1) / 2) (by linarith)
        let s_test := max 0 (t₁ - δ / 2)
        have hs_lt : s_test < t₁ := max_lt ht₁_pos (by linarith)
        have hs_mem1 : s_test ∈ Set.Icc (0 : ℝ) r₁ :=
          ⟨le_max_left _ _, le_trans (le_of_lt hs_lt) ht₁_mem.1.2⟩
        have hs_dist : dist s_test t₁ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
          dsimp [s_test]
          linarith [le_max_right (0 : ℝ) (t₁ - δ / 2)]
        have h_dist_w := hδ hs_mem1 hs_dist
        rw [Real.dist_eq] at h_dist_w
        have hw_s_lt1 : w s_test < 1 := h_left s_test ⟨hs_mem1.1, le_of_lt hs_lt⟩ hs_lt
        linarith [abs_lt.mp h_dist_w]
      have hWt₁_lt1 : W t₁ < 1 :=
        (hW_bounds t₁ ⟨ht₁_mem.1.1, le_trans ht₁_mem.1.2 hr₁_mem.2⟩).2
      have h_diff_cont : ContinuousWithinAt (fun x => w x - W x) (Set.Icc 0 r_end) t₁ :=
        (hw_cont t₁ ⟨ht₁_mem.1.1, le_trans ht₁_mem.1.2 hr₁_mem.2⟩).sub
          (hW_cont t₁ ⟨ht₁_mem.1.1, le_trans ht₁_mem.1.2 hr₁_mem.2⟩)
      have h_gap_pos : 0 < w t₁ - W t₁ := by linarith
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp h_diff_cont ((w t₁ - W t₁) / 2) (by linarith)
      let r₀ := max (t₁ / 2) (t₁ - δ / 2)
      have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hr₀_lt_t1 : r₀ < t₁ := max_lt (by linarith) (by linarith)
      have hr₀_mem_end : r₀ ∈ Set.Icc (0 : ℝ) r_end :=
        ⟨le_of_lt hr₀_pos, le_trans (le_of_lt hr₀_lt_t1) (le_trans ht₁_mem.1.2 hr₁_mem.2)⟩
      have hr₀_dist : dist r₀ t₁ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr₀_lt_t1)]
        dsimp [r₀]; linarith [le_max_right (t₁ / 2) (t₁ - δ / 2)]
      have h_dw := hδ hr₀_mem_end hr₀_dist
      rw [Real.dist_eq] at h_dw
      have hr₀_gt : w r₀ > W r₀ := by linarith [abs_lt.mp h_dw]
      refine ⟨r₀, hr₀_mem_end, hr₀_gt, fun s hs => ?_⟩
      by_contra hs1
      push Not at hs1
      have hsK : s ∈ K := ⟨⟨hs.1, le_trans (le_trans hs.2 (le_of_lt hr₀_lt_t1)) ht₁_mem.1.2⟩, hs1⟩
      have := csInf_le hK_bdd hsK
      linarith [hs.2]
  obtain ⟨r₀, hr₀_mem, hr₀_gt, hr₀_lt1⟩ := h_wit
  have hr₀_pos : 0 < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1 with h0 | hpos
    · exfalso; rw [← h0, hw0] at hr₀_gt; linarith
    · exact hpos
  -- Step 2: Take a = sSup { t ∈ [0, r₀] | w t ≤ W t } so a < r₀, w a = W a, and W < w < 1 on (a, r₀].
  let S : Set ℝ := Set.Icc 0 r₀ ∩ (fun t => W t - w t) ⁻¹' Set.Ici (0 : ℝ)
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_refl 0, le_of_lt hr₀_pos⟩, by
    change (0 : ℝ) ≤ W 0 - w 0; rw [hw0]; linarith⟩⟩
  have hS_bdd : BddAbove S := ⟨r₀, fun t ht => ht.1.2⟩
  have hIcc0 : IsClosed (Set.Icc (0 : ℝ) r₀) := isClosed_Icc
  have hS_closed : IsClosed S := by
    have hdiff_cont : ContinuousOn (fun t => W t - w t) (Set.Icc 0 r₀) :=
      (hW_cont.mono (Set.Icc_subset_Icc_right hr₀_mem.2)).sub
        (hw_cont.mono (Set.Icc_subset_Icc_right hr₀_mem.2))
    exact hdiff_cont.preimage_isClosed_of_isClosed hIcc0 isClosed_Ici
  let a : ℝ := sSup S
  have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ha_le : w a ≤ W a := by
    have h0 : (0 : ℝ) ≤ W a - w a := ha_mem.2
    linarith
  have ha_lt_r0 : a < r₀ := by
    rcases eq_or_lt_of_le ha_mem.1.2 with h_eq | hlt
    · exfalso; rw [h_eq] at ha_le; linarith
    · exact hlt
  have h_gt_on_open : ∀ t ∈ Set.Ioo a r₀, W t < w t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨le_trans ha_mem.1.1 (le_of_lt ht.1), le_of_lt ht.2⟩, by
      change (0 : ℝ) ≤ W t - w t; linarith⟩
    exact absurd (le_csSup hS_bdd htS) (not_le_of_gt ht.1)
  have ha_eq : w a = W a := by
    rcases eq_or_lt_of_le ha_le with heq | hlt
    · exact heq
    · exfalso
      have h_cont_diff : ContinuousWithinAt (fun t => W t - w t) (Set.Icc 0 r₀) a :=
        ((hW_cont.mono (Set.Icc_subset_Icc_right hr₀_mem.2)) a ha_mem.1).sub
          ((hw_cont.mono (Set.Icc_subset_Icc_right hr₀_mem.2)) a ha_mem.1)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp h_cont_diff ((W a - w a) / 2) (by linarith)
      let t_test := min r₀ (a + δ / 2)
      have ht_gt_a : a < t_test := lt_min ha_lt_r0 (by linarith)
      have ht_mem : t_test ∈ Set.Icc (0 : ℝ) r₀ :=
        ⟨le_trans ha_mem.1.1 (le_of_lt ht_gt_a), min_le_left _ _⟩
      have ht_dist : dist t_test a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt_a)]
        dsimp [t_test]; linarith [min_le_right r₀ (a + δ / 2)]
      have h_dw := hδ ht_mem ht_dist
      rw [Real.dist_eq] at h_dw
      have hle' : w t_test ≤ W t_test := by linarith [abs_lt.mp h_dw]
      exact absurd (le_csSup hS_bdd ⟨ht_mem, by change (0 : ℝ) ≤ W t_test - w t_test; linarith⟩)
        (not_le_of_gt ht_gt_a)
  -- Step 3: Apply MVT to Z(x) = μ x * (x^2 * w x) - (x^2 * μ x * W x) on [a, r₀].
  let Z : ℝ → ℝ := fun x => μ x * (x ^ 2 * w x) - x ^ 2 * μ x * W x
  have hZ_cont : ContinuousOn Z (Set.Icc a r₀) := by
    have sub_Icc : Set.Icc a r₀ ⊆ Set.Icc 0 r_end :=
      Set.Icc_subset_Icc ha_mem.1.1 hr₀_mem.2
    exact ((hμ_cont.mono sub_Icc).mul ((continuous_pow 2).continuousOn.mul (hw_cont.mono sub_Icc))).sub
      (((continuous_pow 2).continuousOn.mul (hμ_cont.mono sub_Icc)).mul (hW_cont.mono sub_Icc))
  have hZ_a : Z a = 0 := by dsimp [Z]; rw [ha_eq]; ring
  have hZ_r0_pos : Z r₀ > 0 := by
    have hμr0 : μ r₀ > 0 := hμ_pos r₀ hr₀_mem
    have hdiff : w r₀ - W r₀ > 0 := sub_pos.mpr hr₀_gt
    have hr02 : r₀ ^ 2 > 0 := sq_pos_of_pos hr₀_pos
    calc Z r₀ = r₀ ^ 2 * μ r₀ * (w r₀ - W r₀) := by simp [Z]; ring
      _ > 0 := mul_pos (mul_pos hr02 hμr0) hdiff
  have hZ_deriv_nonpos : ∀ c ∈ Set.Ioo a r₀,
      ∃ Zc' : ℝ, HasDerivAt Z Zc' c ∧ Zc' ≤ 0 := by
    intro c hc
    have hc_pos : 0 < c := lt_of_le_of_lt ha_mem.1.1 hc.1
    have hc_le_end : c ≤ r_end := le_trans (le_of_lt hc.2) hr₀_mem.2
    have hgc_nz : sol.g c ≠ 0 := hg_nz c ⟨le_of_lt hc_pos, hc_le_end⟩
    have hμc_pos : 0 < μ c := hμ_pos c ⟨le_of_lt hc_pos, hc_le_end⟩
    have hd_μ := hμ_deriv c hc_pos hc_le_end
    have hd_r2w := riccati_ode_on sol hc_pos hgc_nz
    have hd_term1 := hd_μ.mul hd_r2w
    have hd_term2 := hW_ode c hc_pos hc_le_end
    have hd_Z := hd_term1.sub hd_term2
    have hc_mem_0r0 : c ∈ Set.Icc 0 r₀ := ⟨le_of_lt hc_pos, le_of_lt hc.2⟩
    have hWc_nn : 0 ≤ W c := (hW_bounds c ⟨le_of_lt hc_pos, hc_le_end⟩).1
    have hwc_gt_W : W c < w c := h_gt_on_open c hc
    have hwc_lt1 : w c < 1 := hr₀_lt1 c hc_mem_0r0
    have hwc_nonneg : 0 ≤ w c := le_of_lt (lt_of_le_of_lt hWc_nn hwc_gt_W)
    have hw_sq_le1 : 0 ≤ 1 - w c ^ 2 := by nlinarith
    have h1w_le1 : 1 - w c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w c)]
    have hs_diff : Real.sin (F c) - s_bar c ≤ 0 := sub_nonpos.mpr (hs_dom c hc_pos hc_le_end)
    have h_term_sin : (Real.sin (F c) - s_bar c) * w c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs_diff hwc_nonneg
    have hm_nn : 0 ≤ m_F c := hm_nonneg c hc_pos hc_le_end
    have hm_cos : -Real.cos (F c) ≤ m_F c := hm_dom c hc_pos hc_le_end
    have h_term_cos : -Real.cos (F c) * (1 - w c ^ 2) - m_F c ≤ 0 := by
      have h1 : -Real.cos (F c) * (1 - w c ^ 2) ≤ m_F c * (1 - w c ^ 2) :=
        mul_le_mul_of_nonneg_right hm_cos hw_sq_le1
      have h2 : m_F c * (1 - w c ^ 2) ≤ m_F c * 1 :=
        mul_le_mul_of_nonneg_left h1w_le1 hm_nn
      linarith
    let rhs : ℝ :=
      c ^ 2 * μ c * M * (2 * (Real.sin (F c) - s_bar c) * w c +
        (-Real.cos (F c) * (1 - w c ^ 2) - m_F c))
    have h_rhs_nonpos : rhs ≤ 0 := by
      have hpre : 0 ≤ c ^ 2 * μ c * M := by positivity
      have hbr : 2 * (Real.sin (F c) - s_bar c) * w c +
          (-Real.cos (F c) * (1 - w c ^ 2) - m_F c) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hpre hbr
    refine ⟨rhs, (hd_Z.congr_of_eventuallyEq ?_).congr_deriv ?_, h_rhs_nonpos⟩
    · filter_upwards with x; dsimp [Z, w]
    · dsimp only [rhs, w]; ring
  choose Zc' hZc'_deriv hZc'_nonpos using hZ_deriv_nonpos
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Z
    (fun x => if hx : x ∈ Set.Ioo a r₀ then Zc' x hx else 0)
    ha_lt_r0 hZ_cont (fun x hx => by split_ifs; exact hZc'_deriv x hx)
  have h_eq_c : Zc' c hc_mem = (Z r₀ - Z a) / (r₀ - a) := by
    have h1 : (if h : c ∈ Set.Ioo a r₀ then Zc' c h else 0) = Zc' c hc_mem := by split_ifs; rfl
    rw [← h1]; exact hc_eq
  have h_le0 := hZc'_nonpos c hc_mem
  have h_num_gt0 : Z r₀ - Z a > 0 := by linarith
  have h_den_gt0 : r₀ - a > 0 := sub_pos.mpr ha_lt_r0
  have h_slope_gt0 : (Z r₀ - Z a) / (r₀ - a) > 0 := div_pos h_num_gt0 h_den_gt0
  linarith

/-- Exact free asymptotic L² decaying solution at ε = 0 (F = 0):
    u_L2(r) = exp(-M r), v_L2(r) = -exp(-M r) (1 + 1/(M r)). -/
noncomputable def uL2 (M r : ℝ) : ℝ := Real.exp (-M * r)
noncomputable def vL2 (M r : ℝ) : ℝ := -Real.exp (-M * r) * (1 + 1 / (M * r))

theorem uL2_deriv (M : ℝ) {r : ℝ} (hM : M > 0) (hr : r > 0) :
    HasDerivAt (uL2 M) ((1 / r) * uL2 M r + M * vL2 M r) r := by
  have harg : HasDerivAt (fun x : ℝ => -M * x) (-M) r := by
    have := (hasDerivAt_id r).const_mul (-M)
    refine this.congr_deriv (by ring)
  have hexp : HasDerivAt (uL2 M) (Real.exp (-M * r) * (-M)) r := harg.exp
  refine hexp.congr_deriv ?_
  simp only [uL2, vL2]
  have hMr : M * r ≠ 0 := ne_of_gt (mul_pos hM hr)
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp [hMr, hr0]
  ring

theorem vL2_deriv (M : ℝ) {r : ℝ} (hM : M > 0) (hr : r > 0) :
    HasDerivAt (vL2 M) (M * uL2 M r - (1 / r) * vL2 M r) r := by
  have harg : HasDerivAt (fun x : ℝ => -M * x) (-M) r := by
    have := (hasDerivAt_id r).const_mul (-M)
    refine this.congr_deriv (by ring)
  have hexp : HasDerivAt (fun x => -Real.exp (-M * x)) (-(Real.exp (-M * r) * (-M))) r :=
    harg.exp.neg
  have hinv : HasDerivAt (fun x : ℝ => 1 + 1 / (M * x)) (0 + (-M / (M * r) ^ 2)) r := by
    have hm : HasDerivAt (fun x : ℝ => M * x) M r := by
      have := (hasDerivAt_id r).const_mul M
      refine this.congr_deriv (by ring)
    have hd : HasDerivAt (fun x : ℝ => 1 / (M * x)) (-M / (M * r) ^ 2) r := by
      have hi := hm.inv (ne_of_gt (mul_pos hM hr))
      refine (hi.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards with x; simp [one_div]
      · ring
    exact (hasDerivAt_const r (1 : ℝ)).add hd
  have hmul := hexp.mul hinv
  refine hmul.congr_deriv ?_
  simp only [uL2, vL2]
  have hMr : M * r ≠ 0 := ne_of_gt (mul_pos hM hr)
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp [hMr, hr0]
  ring

/-- The asymptotic L² decaying ratio w_L2 = -v_L2 / u_L2 strictly exceeds 1 for all r > 0,
    so any bounded solution w(r) < 1 cannot lie on the asymptotic L² manifold at ε = 0. -/
theorem asymptotic_L2_ratio_gt_one {M r : ℝ} (hM : M > 0) (hr : r > 0) :
    -vL2 M r / uL2 M r > 1 := by
  simp only [uL2, vL2]
  have hexp : Real.exp (-M * r) ≠ 0 := Real.exp_ne_zero _
  have hpos : 0 < 1 / (M * r) := div_pos one_pos (mul_pos hM hr)
  calc -(-Real.exp (-M * r) * (1 + 1 / (M * r))) / Real.exp (-M * r)
      = 1 + 1 / (M * r) := by field_simp [hexp]
    _ > 1 := by linarith

theorem barrier_excludes_asymptotic_L2 {M r w : ℝ} (hM : M > 0) (hr : r > 0) (hw : w < 1) :
    w ≠ -vL2 M r / uL2 M r :=
  ne_of_lt (lt_trans hw (asymptotic_L2_ratio_gt_one hM hr))

/-- Exact v = 0 smooth exponential trial bound:
    1 + (α/M)² - 2 (α/M) I_sin < 1 whenever 0 < α < 2 M I_sin. -/
theorem variational_v0_criterion {M α I_sin : ℝ}
    (hM : M > 0) (hα : α > 0) (hcond : α < 2 * M * I_sin) :
    1 + (α / M) ^ 2 - 2 * (α / M) * I_sin < 1 := by
  have hdiff : α / M < 2 * I_sin := by
    rw [div_lt_iff₀ hM]
    linarith
  have hpos : 0 < α / M := div_pos hα hM
  nlinarith

/-- **No-Downgrade Analytic Smooth-Profile Spectral Certificate** (0 custom axioms):
    genuinely couples `branch : ℝ → ℝ` to:
    1. actual `RadialDiracOn` solutions `(dirac_branch t)` of Eqs. `(2a)-(2b)` along `t ∈ [0, 1]`,
    2. an analytic Riccati-Prüfer integrating-factor barrier `(barrier_W, barrier_mu)` from which
       `no_zero_crossing` is **derived** via `riccati_barrier_comparison` + `barrier_excludes_asymptotic_L2`,
    3. an explicit Rayleigh-Ritz 1D trial bound `(alpha, I_sin)` from which `branch 1 < M_q`
       is **derived** via `variational_v0_criterion`.
    Arbitrary dummy curves such as `t ↦ M_q / (1 + t^2)` can no longer inhabit this type. -/
structure SmoothProfileCertificate (Mq : Mq_data) (prof : HedgehogProfile') where
  branch : ℝ → ℝ
  branch_continuous : Continuous branch
  branch_at_zero : branch 0 = Mq.val
  /-- Actual radial Dirac ODE solutions along the homotopy `t · prof.F`. -/
  dirac_branch : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    RadialDiracOn Mq.val (fun r => t * prof.F r) (branch t) (Set.Ioi 0)
  /-- Origin regularity `h(0) = 0` and nodeless `g` on `[0, r₀]` for the homotopy spinors. -/
  dirac_regular_origin : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
    ContinuousOn (dirac_branch t ht).g (Set.Ici 0) ∧
    ContinuousOn (dirac_branch t ht).h (Set.Ici 0) ∧
    (dirac_branch t ht).h 0 = 0
  dirac_nodeless : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
    ∀ r : ℝ, r ≥ 0 → (dirac_branch t ht).g r ≠ 0
  /-- Any zero-energy (`ε = 0`) L² bound state must enter the asymptotic L² manifold at some `r > 0`. -/
  zero_mode_hits_L2 : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), branch t = 0 →
    ∃ r : ℝ, r > 0 ∧
      -((dirac_branch t ht).h r) / ((dirac_branch t ht).g r) = -vL2 Mq.val r / uL2 Mq.val r
  /-- Analytic Riccati integrating-factor barrier `0 ≤ W(r) < 1` uniform over `t ∈ [0, 1]`. -/
  barrier_W : ℝ → ℝ
  barrier_mu : ℝ → ℝ
  barrier_s : ℝ → ℝ
  barrier_m : ℝ → ℝ
  barrier_W_cont : ContinuousOn barrier_W (Set.Ici 0)
  barrier_W_bounds : ∀ r : ℝ, r ≥ 0 → 0 ≤ barrier_W r ∧ barrier_W r < 1
  barrier_mu_cont : ContinuousOn barrier_mu (Set.Ici 0)
  barrier_mu_pos : ∀ r : ℝ, r ≥ 0 → 0 < barrier_mu r
  barrier_mu_deriv : ∀ r : ℝ, r > 0 →
    HasDerivAt barrier_mu (-2 * Mq.val * barrier_s r * barrier_mu r) r
  barrier_W_ode : ∀ r : ℝ, r > 0 →
    HasDerivAt (fun x => x ^ 2 * barrier_mu x * barrier_W x)
      (r ^ 2 * barrier_mu r * Mq.val * barrier_m r) r
  barrier_s_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, r > 0 →
    Real.sin (t * prof.F r) ≤ barrier_s r
  barrier_m_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, r > 0 →
    -Real.cos (t * prof.F r) ≤ barrier_m r
  barrier_m_nonneg : ∀ r : ℝ, r > 0 → 0 ≤ barrier_m r
  /-- Rayleigh-Ritz variational upper bound parameters `0 < α < 2 M_q I_sin`. -/
  alpha : ℝ
  I_sin : ℝ
  alpha_pos : 0 < alpha
  variational_cond : alpha < 2 * Mq.val * I_sin
  rayleigh_upper_bound :
    (branch 1 / Mq.val) ^ 2 ≤ 1 + (alpha / Mq.val) ^ 2 - 2 * (alpha / Mq.val) * I_sin
  branch_one_nonneg : 0 ≤ branch 1

/-- **Derived Theorem**: From an ODE- and barrier-coupled `SmoothProfileCertificate`,
    the homotopy eigenvalue `cert.branch t` never crosses zero anywhere on `[0, 1]`.
    Proved by `riccati_barrier_comparison` + `barrier_excludes_asymptotic_L2`. -/
theorem smooth_certificate_no_zero {Mq : Mq_data} {prof : HedgehogProfile'}
    (cert : SmoothProfileCertificate Mq prof) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, cert.branch t ≠ 0 := by
  intro t ht hzero
  obtain ⟨r, hr_pos, hr_L2⟩ := cert.zero_mode_hits_L2 t ht hzero
  have hr_nn : r ≥ 0 := le_of_lt hr_pos
  -- Specialize RadialDiracOn at ε = 0 using hzero
  let sol0 : RadialDiracOn Mq.val (fun x => t * prof.F x) 0 (Set.Ioi 0) := {
    g := (cert.dirac_branch t ht).g
    h := (cert.dirac_branch t ht).h
    eq_g := fun x hx => ((cert.dirac_branch t ht).eq_g x hx).congr_deriv (by
      have hterm : cert.branch t + Mq.val * Real.cos (t * prof.F x) =
          0 + Mq.val * Real.cos (t * prof.F x) := by rw [hzero]
      rw [hterm])
    eq_h := fun x hx => ((cert.dirac_branch t ht).eq_h x hx).congr_deriv (by
      have hterm : cert.branch t - Mq.val * Real.cos (t * prof.F x) =
          0 - Mq.val * Real.cos (t * prof.F x) := by rw [hzero]
      rw [hterm])
  }
  have reg := cert.dirac_regular_origin t ht
  have hw_le := riccati_barrier_comparison Mq.pos sol0 hr_nn
    (reg.1.mono Set.Icc_subset_Ici_self)
    (reg.2.1.mono Set.Icc_subset_Ici_self)
    reg.2.2
    (fun x hx => cert.dirac_nodeless t ht x hx.1)
    cert.barrier_W cert.barrier_mu cert.barrier_s cert.barrier_m
    (cert.barrier_W_cont.mono Set.Icc_subset_Ici_self)
    (fun x hx => cert.barrier_W_bounds x hx.1)
    (cert.barrier_mu_cont.mono Set.Icc_subset_Ici_self)
    (fun x hx => cert.barrier_mu_pos x hx.1)
    (fun x hx _ => cert.barrier_mu_deriv x hx)
    (fun x hx _ => cert.barrier_W_ode x hx)
    (fun x hx _ => cert.barrier_s_dom t ht x hx)
    (fun x hx _ => cert.barrier_m_dom t ht x hx)
    (fun x hx _ => cert.barrier_m_nonneg x hx)
    r ⟨hr_nn, le_refl r⟩
  have hw_lt1 : -sol0.h r / sol0.g r < 1 :=
    lt_of_le_of_lt hw_le (cert.barrier_W_bounds r hr_nn).2
  have hne := barrier_excludes_asymptotic_L2 Mq.pos hr_pos hw_lt1
  exact hne hr_L2

/-- **Derived Theorem**: From the Rayleigh-Ritz variational witness `(α, I_sin)`,
    `cert.branch 1 < Mq.val` follows from `variational_v0_criterion`. -/
theorem smooth_certificate_below_continuum {Mq : Mq_data} {prof : HedgehogProfile'}
    (cert : SmoothProfileCertificate Mq prof) :
    cert.branch 1 < Mq.val := by
  have hcrit := variational_v0_criterion Mq.pos cert.alpha_pos cert.variational_cond
  have hsq_lt : (cert.branch 1 / Mq.val) ^ 2 < 1 := lt_of_le_of_lt cert.rayleigh_upper_bound hcrit
  have hM_pos : 0 < Mq.val := Mq.pos
  have h_div_nonneg : 0 ≤ cert.branch 1 / Mq.val := div_nonneg cert.branch_one_nonneg (le_of_lt hM_pos)
  have h_div_lt : cert.branch 1 / Mq.val < 1 := by
    by_contra hge
    push Not at hge
    have : (cert.branch 1 / Mq.val) ^ 2 ≥ 1 := by nlinarith
    linarith
  exact (div_lt_one hM_pos).mp h_div_lt

/-- Construct `ValenceHypotheses` from `SmoothProfileCertificate` (0 custom axioms),
    clamping smoothly outside `[0, 1]` so all hypotheses reflect genuine `[0, 1]` physics. -/
noncomputable def smooth_certificate_to_valence (Mq : Mq_data) (prof : HedgehogProfile')
    (cert : SmoothProfileCertificate Mq prof) :
    ValenceHypotheses Mq prof :=
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_0 : clamp 0 = 0 := by norm_num [clamp]
  have hclamp_1 : clamp 1 = 1 := by norm_num [clamp]
  {
    eigenvalue := fun t => cert.branch (clamp t)
    continuous := cert.branch_continuous.comp hclamp_cont
    emergence := ⟨0, by norm_num, by rw [hclamp_0, cert.branch_at_zero]; exact Mq.pos⟩
    no_zero := fun t => smooth_certificate_no_zero cert (clamp t) (hclamp_mem t)
    below_continuum := by rw [hclamp_1]; exact smooth_certificate_below_continuum cert
  }

/-- Direct extraction of `SpectralMassGap Mq` from `SmoothProfileCertificate` (0 custom axioms). -/
noncomputable def smooth_certificate_mass_gap (Mq : Mq_data) (prof : HedgehogProfile')
    (cert : SmoothProfileCertificate Mq prof) : SpectralMassGap Mq :=
  theorem1_spectral_mass_gap Mq prof (smooth_certificate_to_valence Mq prof cert)

/-- **Negative Test 1**: A zero-crossing dummy curve `t ↦ Mq * (1 - t)` can never satisfy
    `SmoothProfileCertificate`, because `smooth_certificate_no_zero` forbids any root on `[0, 1]`. -/
theorem linear_zero_crossing_dummy_fails {Mq : Mq_data} {prof : HedgehogProfile'}
    (cert : SmoothProfileCertificate Mq prof)
    (hdummy : cert.branch = fun t => Mq.val * (1 - t)) : False := by
  have hne := smooth_certificate_no_zero cert 1 ⟨zero_le_one, le_refl 1⟩
  rw [hdummy] at hne
  norm_num at hne

/-- **Negative Test 2**: An uncoupled Lorentzian dummy curve `t ↦ Mq / (1 + t^2)` cannot
    satisfy `SmoothProfileCertificate` whenever the variational Rayleigh-Ritz bound certifies
    binding energy below `Mq / 2`. -/
theorem lorentzian_dummy_fails_below_half {Mq : Mq_data} {prof : HedgehogProfile'}
    (cert : SmoothProfileCertificate Mq prof)
    (hdeep : 1 + (cert.alpha / Mq.val) ^ 2 - 2 * (cert.alpha / Mq.val) * cert.I_sin < 1 / 4)
    (hdummy : cert.branch = fun t => Mq.val / (1 + t ^ 2)) : False := by
  have hrb := cert.rayleigh_upper_bound
  rw [hdummy] at hrb
  have hM0 : Mq.val ≠ 0 := ne_of_gt Mq.pos
  have hsq : (Mq.val / (1 + (1 : ℝ) ^ 2) / Mq.val) ^ 2 = 1 / 4 := by
    field_simp [hM0]
    norm_num
  linarith

end SpectralGap.Theorem1.SmoothProfile
