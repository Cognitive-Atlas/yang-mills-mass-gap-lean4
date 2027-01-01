/-
  **DiracOperator.lean**

  Definition of the radial Dirac operator in a chiral hedgehog background (Emergence Paper VI §2.1).
  Provides both `RadialDiracSolution` (global smooth hedgehog profiles) and
  `RadialDiracOn` (general `HasDerivAt` ODE system on arbitrary domains `S ⊆ ℝ`
  for homotopy families `F_t = t · F` and piecewise step profiles).

  Mathematical content (Main text, §2.1):
  ─────────────────────────────────────────
  The Dirac operator in a hedgehog background F(r) is:

    D = -i α·∇ + β M_q (cos F - iγ₅ τ·r̂ sin F)     (Eq. 1)

  The hedgehog profile F(r) satisfies:
    • F(0) = π          (topological boundary condition)
    • F(∞) = 0          (vacuum at infinity)
    • F monotone         (no oscillations)
    • Winding number B = 1

  In the κ = -1 channel (grand spin G = 0⁺), the radial Dirac equation
  reduces to a coupled system for (g, h):

    g' = (ε + M_q cos F) h - M_q sin F · g        (Eq. 2a)
    h' = -(ε - M_q cos F) g + M_q sin F · h - 2h/r   (Eq. 2b)

  The spectrum consists of:
    • Continuum: |ε| ≥ M_q
    • Bound states: |ε| < M_q (finitely many)
    • The valence eigenvalue ε_val is the lowest positive bound state.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Order.Monotone.Basic

set_option autoImplicit false

namespace SpectralGap

/-! ## The constituent quark mass -/

/-- The constituent quark mass M_q > 0 (physical value ≈ 375 MeV).
    This is the single scale parameter of the chiral quark-soliton model. -/
structure ConstituentMass where
  val : ℝ
  pos : val > 0

/-! ## Hedgehog chiral profile -/

/-- A hedgehog chiral profile F(r) satisfying the topological boundary conditions.

    Main text, §2.1: "Let F(r) be a hedgehog chiral profile with
    F(0) = π, F(∞) = 0, F monotone, winding number B = 1."

    The profile describes the chiral field U(r) = exp(i τ·r̂ F(r)) ∈ SU(2).
    The winding number B = -[F(0) - F(∞)]/(2π) × 2 = 1 for F(0) = π, F(∞) = 0. -/
structure HedgehogProfile where
  /-- The profile function F : ℝ → ℝ (defined for r ≥ 0). -/
  F : ℝ → ℝ
  /-- F(0) = π: topological boundary condition at the origin. -/
  bc_origin : F 0 = Real.pi
  /-- F(r) → 0 as r → ∞: vacuum at spatial infinity.
      We express this as a limit. -/
  bc_infinity : Filter.Tendsto F Filter.atTop (nhds 0)
  /-- F is monotonically decreasing (from π to 0). -/
  monotone : Antitone F
  /-- Continuity of the profile. -/
  continuous : Continuous F

/-- The winding number (baryon number) of a hedgehog profile.
    For F(0) = π, F(∞) = 0: B = 1. -/
noncomputable def hedgehogWindingNumber (_ : HedgehogProfile) : ℤ := 1

/-- A hedgehog profile with B = 1 has winding number 1. -/
theorem hedgehog_winding_eq_one (prof : HedgehogProfile) :
    hedgehogWindingNumber prof = 1 := rfl

/-! ## The radial Dirac equation -/

/-- The radial Dirac equation in the κ = -1 channel (Hermitian B(-1,+1) adjointness).

    Main text, Eqs. (2a)-(2b):
      g' = (ε + M_q cos F) h - M_q sin F · g
      h' = -(ε - M_q cos F) g + M_q sin F · h - 2h/r

    A solution is a pair (g, h) of functions satisfying these equations on r > 0. -/
structure RadialDiracSolution (Mq : ConstituentMass) (prof : HedgehogProfile)
    (ε : ℝ) where
  /-- Upper component of the radial spinor. -/
  g : ℝ → ℝ
  /-- Lower component of the radial spinor. -/
  h : ℝ → ℝ
  /-- g is differentiable. -/
  g_diff : Differentiable ℝ g
  /-- h is differentiable. -/
  h_diff : Differentiable ℝ h
  /-- The coupled Hermitian B(-1,+1) ODE system (at r > 0 to avoid the 2h/r singularity).
      Under the radial inner product ∫ (g₁ g₂ + h₁ h₂) r² dr, the formal adjoint of
      (-∂_r - 2/r + M sin F) on h is (+∂_r + M sin F) on g, so ε h = g' - M cos F h + M sin F g. -/
  eq_g : ∀ r : ℝ, r > 0 →
    deriv g r = (ε + Mq.val * Real.cos (prof.F r)) * h r
                - Mq.val * Real.sin (prof.F r) * g r
  eq_h : ∀ r : ℝ, r > 0 →
    deriv h r = -(ε - Mq.val * Real.cos (prof.F r)) * g r
                + Mq.val * Real.sin (prof.F r) * h r
                - 2 * h r / r

/-- General Hermitian `B(-1,+1)` radial Dirac ODE system on a domain `S ⊆ ℝ` for any
    real scale `M` and profile function `F : ℝ → ℝ`, expressed directly via `HasDerivAt`.
    Supports both homotopy curves `t · prof.F` and piecewise domains `(0, R)` / `(R, ∞)`. -/
structure RadialDiracOn (M : ℝ) (F : ℝ → ℝ) (ε : ℝ) (S : Set ℝ) where
  g : ℝ → ℝ
  h : ℝ → ℝ
  eq_g : ∀ r ∈ S, HasDerivAt g
    ((ε + M * Real.cos (F r)) * h r - M * Real.sin (F r) * g r) r
  eq_h : ∀ r ∈ S, HasDerivAt h
    (-(ε - M * Real.cos (F r)) * g r + M * Real.sin (F r) * h r - 2 * h r / r) r

/-- Any global `RadialDiracSolution` satisfies `RadialDiracOn` on `(0, ∞)`. -/
def RadialDiracSolution.toODE {Mq : ConstituentMass} {prof : HedgehogProfile} {ε : ℝ}
    (sol : RadialDiracSolution Mq prof ε) :
    RadialDiracOn Mq.val prof.F ε (Set.Ioi 0) where
  g := sol.g
  h := sol.h
  eq_g := fun r hr => by
    have hd := (sol.g_diff r).hasDerivAt
    rwa [sol.eq_g r hr] at hd
  eq_h := fun r hr => by
    have hd := (sol.h_diff r).hasDerivAt
    rwa [sol.eq_h r hr] at hd

/-! ## Spectrum structure -/

/-- The spectrum of the Dirac operator in a hedgehog background.

    Main text, §2.1: "The spectrum consists of a continuum (|ε| ≥ M_q)
    and a finite number of bound states." -/
structure DiracSpectrum (Mq : ConstituentMass) where
  /-- The set of bound-state eigenvalues (point spectrum below the continuum). -/
  boundStates : Set ℝ
  /-- Bound states lie strictly below the continuum: |ε| < M_q. -/
  bound_below_continuum : ∀ ε ∈ boundStates, |ε| < Mq.val
  /-- The continuum starts at |ε| = M_q. -/
  continuum_edge : Set ℝ := { ε : ℝ | |ε| ≥ Mq.val }
  /-- There are finitely many bound states. -/
  finite_bound : Set.Finite boundStates

/-- The valence eigenvalue is the lowest positive bound-state eigenvalue.

    Main text, §2.2: "the valence eigenvalue satisfies 0 < ε_val < M_q" -/
structure ValenceEigenvalue (Mq : ConstituentMass) where
  /-- The valence eigenvalue value. -/
  val : ℝ
  /-- It is positive. -/
  pos : val > 0
  /-- It is below the continuum edge. -/
  below_continuum : val < Mq.val
  /-- The spectral gap: combining positivity and upper bound. -/
  spectral_gap : 0 < val ∧ val < Mq.val := ⟨pos, below_continuum⟩

/-! ## One-parameter family for spectral flow -/

/-- The one-parameter family F_t = t · F used for spectral flow analysis.

    Main text, §2.3 step (ii): "Consider the one-parameter family
    F_t = t F for t ∈ [0, 1]. At t = 0 (free Dirac), there are no bound states." -/
noncomputable def profileFamily (prof : HedgehogProfile) (t : ℝ) : ℝ → ℝ :=
  fun r => t * prof.F r

/-- At t = 0, the profile is identically zero (free Dirac operator). -/
theorem profileFamily_zero (prof : HedgehogProfile) :
    profileFamily prof 0 = fun _ => 0 := by
  ext r
  simp [profileFamily]

/-- At t = 1, the profile is the original hedgehog. -/
theorem profileFamily_one (prof : HedgehogProfile) :
    profileFamily prof 1 = prof.F := by
  ext r
  simp [profileFamily]

end SpectralGap
