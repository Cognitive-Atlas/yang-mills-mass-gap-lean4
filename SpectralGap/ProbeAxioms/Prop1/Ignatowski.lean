/-
  SpectralGap/ProbeAxioms/Prop1/Ignatowski.lean

  AXIOM MODULE: Ignatowski's theorem (1910)

  Axiomatizes the published result that the group of coordinate
  transformations preserving a finite invariant maximum speed
  is necessarily the Lorentz group (not the Galilean group).

  The theorem was originally proved by W. von Ignatowsky in 1910
  using only the relativity principle, homogeneity, isotropy,
  and the group property of transformations — WITHOUT assuming
  the constancy of the speed of light.

  Key insight: The existence of a finite invariant speed is
  SUFFICIENT to derive the Lorentz transformations. The specific
  value c of this speed is then determined experimentally.

  References:
  - W. von Ignatowsky, "Einige allgemeine Bemerkungen zum
    Relativitätsprinzip", Phys. Z. 11 (1910) 972-976.
  - J.-M. Lévy-Leblond, "One more derivation of the Lorentz
    transformation", Am. J. Phys. 44 (1976) 271-277.
  - Foundation Paper III, Prop 1 .

  Author: F. Déchery
  Date: November 2026

-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace SpectralGap.ProbeAxioms.Prop1

/-! ## Spacetime Structure

We axiomatize the minimal spacetime structure needed for
Ignatowski's theorem: a 1+1D boost group satisfying
homogeneity, isotropy, and the group property. -/

/-- A spacetime point in 1+1 dimensions (t, x).
    The full 3+1D case follows by isotropy. -/
structure SpacetimePoint where
  t : ℝ
  x : ℝ

/-- A boost transformation parameterized by velocity v.
    We axiomatize the transformation rather than constructing it,
    because Ignatowski's theorem tells us the FORM of the
    transformation from the axioms. -/
structure BoostTransformation where
  /-- The relative velocity parameter -/
  velocity : ℝ
  /-- The transformation maps spacetime points to spacetime points -/
  transform : SpacetimePoint → SpacetimePoint

/-! ## Ignatowski Axioms

The four input axioms for Ignatowski's derivation.
These are NOT the probe axioms A1-A3 — they are the
mathematical hypotheses of the published theorem. -/

/-- The axioms for a family of boost transformations.
    These encode the "reasonable" properties of coordinate
    transformations between inertial frames. -/
structure IgnatowskiAxioms where
  /-- The family of boosts, parameterized by velocity -/
  boost : ℝ → BoostTransformation
  /-- I1 (Relativity principle): The laws of physics are the same
      in all inertial frames. Encoded as: the boost composition
      is closed — boosting by v₁ then v₂ gives another boost. -/
  closure : ∀ v₁ v₂ : ℝ, ∃ v₃ : ℝ,
    ∀ p : SpacetimePoint,
      (boost v₂).transform ((boost v₁).transform p) =
      (boost v₃).transform p
  /-- I2 (Homogeneity): The transformation is linear in (t, x).
      Encoded as: the transformation preserves the origin. -/
  homogeneity : ∀ v : ℝ,
    (boost v).transform ⟨0, 0⟩ = ⟨0, 0⟩
  /-- I3 (Isotropy): Space is isotropic — reversing the velocity
      gives the inverse transformation (up to spatial reflection). -/
  isotropy : ∀ v : ℝ, ∀ p : SpacetimePoint,
    (boost (-v)).transform ((boost v).transform p) = p
  /-- I4 (Finite invariant speed): There exists a finite speed c > 0
      that is invariant under all boosts. This is A2 reformulated
      as a mathematical condition on the transformation group. -/
  invariant_speed : ℝ
  invariant_speed_pos : invariant_speed > 0
  speed_invariance : ∀ v : ℝ, ∀ p : SpacetimePoint,
    p.x = invariant_speed * p.t →
    ((boost v).transform p).x = invariant_speed * ((boost v).transform p).t

/-! ## The Lorentz Group

Axiomatization of the Lorentz group as the OUTPUT of
Ignatowski's theorem. -/

/-- The Lorentz group structure.
    A boost by velocity v with invariant speed c takes the form:
    t' = γ(t - vx/c²), x' = γ(x - vt)
    where γ = 1/√(1 - v²/c²). -/
structure LorentzGroup where
  /-- The invariant speed (speed of light) -/
  c : ℝ
  /-- c > 0 -/
  c_pos : c > 0
  /-- The Lorentz factor γ(v) = 1/√(1 - v²/c²) -/
  gamma : ℝ → ℝ
  /-- γ(v) > 0 for |v| < c -/
  gamma_pos : ∀ v : ℝ, |v| < c → gamma v > 0
  /-- γ(0) = 1 -/
  gamma_zero : gamma 0 = 1
  /-- The boost transformation in Lorentz form -/
  lorentz_boost : ℝ → BoostTransformation
  /-- The boost preserves the invariant speed -/
  preserves_c : ∀ v : ℝ, |v| < c → ∀ p : SpacetimePoint,
    p.x = c * p.t →
    (lorentz_boost v).transform p =
    ⟨gamma v * (p.t - v * p.x / (c * c)),
     gamma v * (p.x - v * p.t)⟩
  /-- The metric ds² = c²dt² - dx² is invariant -/
  metric_invariance : ∀ v : ℝ, |v| < c → ∀ p : SpacetimePoint,
    let p' := (lorentz_boost v).transform p
    c * c * p'.t * p'.t - p'.x * p'.x =
    c * c * p.t * p.t - p.x * p.x

/-! ## Ignatowski's Theorem (1910) -/

/-! ## Ignatowski's Theorem (1910)

    The group of coordinate transformations satisfying the
    relativity principle (I1), homogeneity (I2), isotropy (I3),
    and preserving a finite invariant speed (I4) is necessarily
    the Lorentz group.

    Consolidated into `probe_axioms_data`.
    The structures `IgnatowskiAxioms` and `LorentzGroup` provide the
    formal type definitions for the classification. -/

end SpectralGap.ProbeAxioms.Prop1
