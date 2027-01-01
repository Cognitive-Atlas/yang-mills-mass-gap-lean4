/-
  SpectralGap/ProbeAxioms/Foundations/ProbeConstraints.lean

  FOUNDATION MODULE: The three probe axioms A1, A2, A3
  from Foundation Paper III (Foundation Paper III, F. Déchery, 2026)

  These three axioms characterize the physical constraints on
  any measurement probe π embedded in the nonlinear physical field:

  A1 (Finite resolution): E_π > 0 — every measurement requires energy
  A2 (Signal bound):      v_π ≤ c — finite maximum propagation speed
  A3 (Constitutive):      probe ∈ field   — the probe is an excitation of G

  The axioms are not postulated independently: each is the physical
  instantiation of one arm of the Objectivity Triad (Foundation Paper I, Axioms 1-3)
  when applied to a physical probe embedded in the physical field.

  Reference: companion axiomatic paper, §2, Props 0-0b.
  Reference: Foundation Paper I (Foundation Paper I), §3, Objectivity Triad.

  Author: F. Déchery
  Date: November 2026

-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace SpectralGap.ProbeAxioms.Foundations

/-! ## The Physical Field

The nonlinear physical field is the generative layer that underwrites
observable phenomena. Its existence is established in Foundation Paper I
(Objectivity Triad → two-level architecture nonlinear/linear/probe). -/

/-- The nonlinear physical field. We axiomatize it as an opaque type
    with the minimal structure needed for the probe axioms.
    The internal structure of G (nonlinear, non-separable field)
    is established in Foundation Paper II (SSR). -/
opaque PhysicalField : Type

/-- A measurement probe is an excitation of the physical field.
    This is a physical entity, not a mathematical abstraction.
    It has energy, propagation speed, and is constitutively
    embedded in the physical field (it IS part of it, not external to it). -/
structure Probe where
  /-- The energy cost of the measurement. A1 requires E > 0. -/
  energy : ℝ
  /-- The maximum propagation speed of the probe. -/
  maxSpeed : ℝ
  /-- The probe is an excitation of G (A3: constitutive embedding).
      This is encoded as a Prop rather than a function,
      because the embedding is a structural fact, not a map. -/
  isExcitationOfG : Prop

/-! ## The Three Probe Axioms

Each axiom is a constraint on any admissible measurement probe.
Together they derive the Wightman axioms W1-W6 (Props 1-7). -/

/-- **Axiom A1 (Finite Resolution / Non-zero Energy Cost)**

    Every measurement of the field requires a strictly positive
    energy transfer from the probe to the measured system.

    Physical content: No measurement is "free" — the probe always
    perturbs the system. This is not Heisenberg's uncertainty
    (which is a consequence of the linear Hilbert-space formalism) but a structural fact about
    the interaction between probe and field.

    Reference: Foundation Paper III, §2.1, Axiom A1 . -/
structure AxiomA1 (π : Probe) : Prop where
  /-- The probe energy is strictly positive -/
  energy_pos : π.energy > 0

/-- **Axiom A2 (Signal Bound / Finite Maximum Propagation Speed)**

    The probe's propagation speed is bounded by a universal constant c > 0.
    This is the physical input for Proposition 1 (Lorentz invariance).

    Physical content: There exists a finite maximum speed for any
    physical signal, which is the same for all probes (universality).

    Reference: Foundation Paper III, §2.2, Axiom A2 .
    Published basis: Ignatowski (1910), Lévy-Leblond (1976). -/
structure AxiomA2 (π : Probe) (c : ℝ) : Prop where
  /-- The speed of light is positive -/
  c_pos : c > 0
  /-- The probe speed is bounded by c -/
  speed_bound : π.maxSpeed ≤ c

/-- **Axiom A3 (Constitutive Embedding)**

    The probe π is an excitation of the nonlinear physical field: it is not
    external to the physical field but part of it. This makes the measurement
    process self-referential in a precise sense: the measuring
    device is made of the same stuff as the measured system.

    Physical content: This is the key axiom that makes the
    spectral truncation irreducible (C4 in Prop 2) and forces
    complexification (Prop 4). It distinguishes the framework
    from standard measurement theory where the observer is external.

    Reference: Foundation Paper III, §2.3, Axiom A3 . -/
structure AxiomA3 (π : Probe) : Prop where
  /-- The probe is an excitation of the field -/
  embedded : π.isExcitationOfG

/-! ## Combined Probe Constraints -/

/-- The complete set of probe constraints A1 ∧ A2 ∧ A3.
    Any admissible measurement probe must satisfy all three. -/
structure ProbeConstraints (π : Probe) (c : ℝ) : Prop where
  /-- A1: Finite resolution -/
  a1 : AxiomA1 π
  /-- A2: Signal bound -/
  a2 : AxiomA2 π c
  /-- A3: Constitutive embedding -/
  a3 : AxiomA3 π

/-- Extract A1 from combined constraints -/
theorem ProbeConstraints.energy_pos {π : Probe} {c : ℝ}
    (h : ProbeConstraints π c) : π.energy > 0 :=
  h.a1.energy_pos

/-- Extract the speed bound from combined constraints -/
theorem ProbeConstraints.speed_bounded {π : Probe} {c : ℝ}
    (h : ProbeConstraints π c) : π.maxSpeed ≤ c :=
  h.a2.speed_bound

/-- Extract c > 0 from combined constraints -/
theorem ProbeConstraints.c_positive {π : Probe} {c : ℝ}
    (h : ProbeConstraints π c) : c > 0 :=
  h.a2.c_pos

/-! ## Probe-to-Triad Bridge (Prop 0)

The three axioms A1-A3 are not postulated independently:
each is the physical instantiation of one arm of the
Objectivity Triad [Foundation Paper I, Axioms 1-3].

MOP → A1 (E_π > 0): Manifestational Objectivity requires
  that measurements produce definite records, which requires
  a non-zero energy exchange.

RIP → A2 (v_π ≤ c): Representation Invariance requires
  that no observer-dependent frame can be privileged,
  which forces a finite invariant speed.

NSP → A3 (probe ∈ field): Non-Separability requires that the
  probe cannot be isolated from the system it measures.

Reference: Foundation Paper III, Prop 0 . -/

/-- The Objectivity Triad from Foundation Paper I. -/
structure ObjectivityTriad where
  /-- MOP: Manifestational Objectivity Principle -/
  mop : Prop
  /-- RIP: Representation Invariance Principle -/
  rip : Prop
  /-- NSP: Non-Separability Principle -/
  nsp : Prop

/- Proposition 0 (Triad-to-Probe Bridge, Foundation Paper I -> Foundation Paper III conceptual derivation, unused in core chain) -/

end SpectralGap.ProbeAxioms.Foundations
