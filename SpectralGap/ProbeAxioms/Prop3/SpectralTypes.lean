/-
  SpectralGap/ProbeAxioms/Prop3/SpectralTypes.lean

  BASE TYPES for the spectral condition derivation.

  Extracted from StabilityLemma.lean to break the import cycle
  between PhysicalFieldFramework.lean and StabilityLemma.lean.

  Contains:
  - FieldState (physical state with 4-momentum)
  - vacuumMomentum (the zero 4-momentum)
  - SpectralCondition (Wightman W2)

  Author: F. Déchery
  Date: November 2026

-/

import SpectralGap.ProbeAxioms.Prop3.ForwardCone

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace SpectralGap.ProbeAxioms.Prop3

open SpectralGap.ProbeAxioms.Prop1

/-- A state carrier with 4-momentum (NOT constrained a priori to the forward light cone;
    cone membership `inClosedForwardCone` is derived dynamically from energy non-negativity
    plus relativistic boost covariance in `tachyon_exclusion_general`). -/
structure FieldState where
  /-- The 4-momentum of the state -/
  momentum : FourMomentum
  /-- Label distinguishing states -/
  label : Nat

/-- The vacuum 4-momentum (0, 0). -/
def vacuumMomentum : FourMomentum := ⟨0, 0⟩

/-- The canonical vacuum state witness. -/
def vacuumState : FieldState where
  momentum := vacuumMomentum
  label := 0

/-- The spectral condition (Wightman axiom W2) parameterized cleanly over a state carrier
    `(State : Type, mom : State → FourMomentum)` without presupposing cone membership. -/
structure SpectralCondition (State : Type) (mom : State → FourMomentum) where
  /-- All states have non-negative energy (p⁰ ≥ 0) -/
  energy_nonneg : ∀ s : State, (mom s).energy ≥ 0
  /-- All states have non-negative mass squared (p² ≥ 0) -/
  mass_sq_nonneg : ∀ s : State, massSquared (mom s) ≥ 0
  /-- All 4-momenta lie in the closed forward light cone -/
  forward_cone : ∀ s : State, inClosedForwardCone (mom s)

end SpectralGap.ProbeAxioms.Prop3
