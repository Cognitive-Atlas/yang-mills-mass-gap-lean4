/-
  **SpectralFlow.lean**

  Step (ii) of Theorem 1: Monotone spectral flow.

  Mathematical content (Main text, §2.3, step ii):
  ──────────────────────────────────────────────────
  Consider the one-parameter family F_t = t · F for t ∈ [0, 1].

  • At t = 0 (free Dirac): no bound states.
  • Below threshold t_c ≈ 0.40: no bound state has emerged from +M_q.
  • Above t_c (e.g. t = 0.45): a bound state EMERGES from +M_q with
    ε = 352.0 MeV > 0 (canonical Hartree-Fock fixed point at Φ(362)).
  • For t ∈ [0.45, 1.00]: ε(t) varies continuously (Kato perturbation theory)
    and descends monotonically while remaining strictly positive.
  • On the subcritical soliton window (R < R_c), ε = 0 ∉ σ_point(D(tF)),
    so the eigenvalue CANNOT CROSS ZERO by the intermediate value theorem.

  Therefore: ε_val(1) > 0 at the physical point t = 1.

  Canonical Hermitian B(-1,+1) spectral flow at Φ(362) (Emergence Paper VI Table 1):
    t = 0.40 → none (below threshold)
    t = 0.45 → ε = 352.0 MeV  (emergence from +M_q)
    t = 0.50 → ε = 337.3 MeV
    t = 0.60 → ε = 297.2 MeV
    t = 0.70 → ε = 251.0 MeV
    t = 0.80 → ε = 205.3 MeV
    t = 0.90 → ε = 164.0 MeV
    t = 1.00 → ε = 128.8 MeV  (physical fixed point)
-/

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace SpectralGap

/-! ## The spectral flow -/

/-- The spectral flow: eigenvalue ε as a function of the interpolation
    parameter t ∈ [0, 1].

    Paper: "Consider the one-parameter family F_t = tF for t ∈ [0, 1]" -/
structure SpectralFlowData where
  /-- The eigenvalue as a function of t (defined for t where a bound state exists). -/
  ε : ℝ → ℝ
  /-- The emergence threshold: smallest t where a bound state appears. -/
  t_emerge : ℝ
  /-- The emergence threshold is positive (no bound state at t = 0). -/
  t_emerge_pos : t_emerge > 0
  /-- The emergence threshold is before t = 1. -/
  t_emerge_lt_one : t_emerge < 1
  /-- At emergence, the eigenvalue is positive (enters from positive continuum +M_q).

      Canonical Φ(362) flow: at t = 0.45, ε = 352.0 MeV > 0. -/
  emerge_positive : ε t_emerge > 0
  /-- ε(t) is continuous for t ≥ t_emerge (Kato perturbation theory).

      Paper: "ε(t) remains strictly positive and varies continuously
      (Kato perturbation theory)."

      Reference: Kato, T. (1966). Perturbation Theory for Linear Operators,
      Ch. VII, §3. Upgraded from Prop to Continuous ε. -/
  ε_continuous : Continuous ε

/-! ## The intermediate value theorem argument -/

/-- **Key lemma**: If ε is continuous, starts positive, and never equals zero,
    then ε remains positive forever.

    This is the intermediate value theorem in contrapositive form:
    if ε(t₀) > 0 and ε(t₁) < 0 for some t₁ > t₀, then by IVT there exists
    t* ∈ (t₀, t₁) with ε(t*) = 0, contradicting the Wronskian obstruction.

    Paper: "the eigenvalue cannot cross zero"

    FULLY PROVED — NO SORRY. Uses Mathlib's `intermediate_value_Icc'`. -/
theorem ivt_no_crossing
    (ε : ℝ → ℝ)
    (h_cont : Continuous ε)
    (t₀ : ℝ) (h_pos : ε t₀ > 0)
    (h_no_zero : ∀ t : ℝ, ε t ≠ 0)
    (t : ℝ) (ht : t ≥ t₀) :
    ε t > 0 := by
  -- Proof by contradiction: assume ε t ≤ 0.
  by_contra h_neg
  push Not at h_neg
  rcases eq_or_lt_of_le h_neg with h_eq | h_lt
  · -- Case ε t = 0: direct contradiction with h_no_zero
    exact absurd h_eq (h_no_zero t)
  · -- Case ε t < 0: by IVT, ∃ s ∈ [t₀, t] with ε s = 0.
    -- Use intermediate_value_Icc' for the continuous ε
    -- on [t₀, t] with ε(t₀) > 0 and ε(t) < 0.
    have h_le : t₀ ≤ t := ht
    have h_cont_on : ContinuousOn ε (Set.Icc t₀ t) :=
      h_cont.continuousOn
    -- 0 ∈ Icc (ε t) (ε t₀) since ε(t) < 0 < ε(t₀)
    have h_mem : (0 : ℝ) ∈ Set.Icc (ε t) (ε t₀) :=
      ⟨le_of_lt h_lt, le_of_lt h_pos⟩
    -- intermediate_value_Icc': Icc (f b) (f a) ⊆ f '' Icc a b
    have h_ivt := intermediate_value_Icc' h_le h_cont_on
    obtain ⟨c, _, hc_eq⟩ := h_ivt h_mem
    -- c ∈ [t₀, t] and ε(c) = 0, contradicting h_no_zero
    exact absurd hc_eq (h_no_zero c)

end SpectralGap
