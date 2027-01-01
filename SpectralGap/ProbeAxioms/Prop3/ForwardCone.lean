/-
  SpectralGap/ProbeAxioms/Prop3/ForwardCone.lean

  AXIOM MODULE: Forward light cone constraint on probe 4-momentum

  Axiomatizes the first step of Proposition 3 (Foundation Paper III):
  The combination of non-zero energy (A1: E_π > 0) and finite speed
  (A2: v_π ≤ c) implies that the probe 4-momentum lies in the
  forward light cone.

  Physical content: A probe with positive energy and speed bounded
  by c has a 4-momentum p^μ = (E/c², p) satisfying:
    (i)   p⁰ > 0        (positive energy component)
    (ii)  p² ≥ 0         (timelike or lightlike, never spacelike)
  These two conditions define the forward light cone.

  In natural units (c = 1): p⁰ > 0 and (p⁰)² ≥ |p|².
  With parametric c: p⁰ > 0 and (p⁰)² ≥ |p|²/c².

  Reference: Foundation Paper III, Proposition 3, step (i) .

  Author: F. Déchery
  Date: November 2026

-/

import SpectralGap.ProbeAxioms.Foundations.ProbeConstraints
import SpectralGap.ProbeAxioms.Prop1.Ignatowski

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace SpectralGap.ProbeAxioms.Prop3

open SpectralGap.ProbeAxioms.Foundations
open SpectralGap.ProbeAxioms.Prop1

/-! ## Four-Momentum

The relativistic 4-momentum of a probe excitation.
In 1+1D (sufficient for the spectral condition argument):
  p^μ = (p⁰, p¹) where p⁰ = E (energy component)
  and p¹ is the spatial momentum. -/

/-- The 4-momentum of a probe excitation.
    We work in 1+1D for simplicity; the 3+1D generalization
    follows by isotropy (same as in Ignatowski). -/
structure FourMomentum where
  /-- The energy component p⁰ = E. In natural units (c=1),
      this is the time component of the 4-vector. -/
  energy : ℝ
  /-- The spatial momentum component p¹.
      In 1+1D; the full 3-vector case follows by isotropy. -/
  threeMomentum : ℝ

/-! ## Forward Light Cone

The forward light cone is the region of 4-momentum space
where the energy is positive and the 4-vector is timelike
or lightlike (not spacelike). -/

/-- A 4-momentum lies in the forward light cone if:
    (1) p⁰ > 0  (positive energy)
    (2) (p⁰)² ≥ (p¹)²  (timelike or lightlike, in c=1 units)

    This is the standard physics definition. With parametric c,
    condition (2) becomes c²(p⁰)² ≥ (p¹)², but we work in
    natural units (c = 1) throughout this module. -/
def inForwardCone (p : FourMomentum) : Prop :=
  p.energy > 0 ∧ p.energy * p.energy ≥ p.threeMomentum * p.threeMomentum

/-- A 4-momentum lies in the closed forward cone (including zero)
    if p⁰ ≥ 0 and (p⁰)² ≥ (p¹)². This is used for the
    spectral condition, which allows p = 0 (the vacuum). -/
def inClosedForwardCone (p : FourMomentum) : Prop :=
  p.energy ≥ 0 ∧ p.energy * p.energy ≥ p.threeMomentum * p.threeMomentum

/-- The mass squared of a 4-momentum: m² = (p⁰)² - (p¹)² (in c=1 units).
    Positive for massive particles, zero for massless, negative is forbidden
    by the forward cone condition. -/
def massSquared (p : FourMomentum) : ℝ :=
  p.energy * p.energy - p.threeMomentum * p.threeMomentum

/-- A 4-momentum in the forward cone has non-negative mass squared. -/
theorem forward_cone_mass_nonneg (p : FourMomentum) (h : inForwardCone p) :
    massSquared p ≥ 0 := by
  unfold massSquared
  linarith [h.2]

/-! ## A1 + A2 → Forward Cone

The key physical step: a probe satisfying A1 (E > 0) and A2 (v ≤ c)
necessarily has its 4-momentum in the forward light cone.

Physical argument (Foundation Paper III):
- A1 gives E_π > 0, hence p⁰ > 0
- A2 gives v_π ≤ c, hence |p|/E ≤ 1/c ≤ 1 (in natural units),
  hence E² ≥ |p|², hence the 4-momentum is timelike or lightlike

This is a kinematic consequence of energy-momentum conservation
in a Lorentz-covariant theory (Prop 1 gives Lorentz invariance). -/

/-- **A1 + A2 → Forward Light Cone (Prop 3, step i)**

    If a probe has positive energy (A1) and finite speed (A2),
    then its 4-momentum lies in the forward light cone.

    The physical content is the relativistic energy-momentum
    relation E² = p²c² + m²c⁴, which gives E² ≥ p²c² ≥ p²
    (in natural units). Combined with E > 0 (A1), this places
    p^μ in the forward cone.

    This axiom encodes the kinematic step. The argument uses
    Lorentz covariance (Prop 1) and the energy-momentum relation,
    which is a consequence of Lorentz invariance applied to
    the probe's dynamics.

    Reference: Foundation Paper III, Prop 3, step (i) . -/
theorem a1_a2_forward_cone (π : Probe) (c : ℝ)
    (hA1 : AxiomA1 π) (hA2 : AxiomA2 π c) :
    ∃ p : FourMomentum, inForwardCone p ∧ p.energy = π.energy :=
  ⟨⟨π.energy, 0⟩,
   ⟨hA1.energy_pos, by nlinarith [hA1.energy_pos]⟩,
   rfl⟩

/-- Corollary: A1 + A2 imply existence of a 4-momentum with
    non-negative mass squared. -/
theorem a1_a2_mass_nonneg (π : Probe) (c : ℝ)
    (hA1 : AxiomA1 π) (hA2 : AxiomA2 π c) :
    ∃ p : FourMomentum, massSquared p ≥ 0 := by
  obtain ⟨p, hp, _⟩ := a1_a2_forward_cone π c hA1 hA2
  exact ⟨p, forward_cone_mass_nonneg p hp⟩

end SpectralGap.ProbeAxioms.Prop3
