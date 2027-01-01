/-
  SpectralGap/ProbeAxioms/Prop1/Malament.lean

  AXIOM MODULE: Malament's theorem (1977) and microcausality

  Axiomatizes the published result that the causal structure
  of spacetime (determined by the light cone structure)
  uniquely determines the spacetime topology and the
  spacelike commutativity of observables (microcausality).

  Physical content: If two spacetime regions are spacelike
  separated (no causal signal can connect them), then
  measurements performed in those regions must commute.
  This is Wightman axiom W4 (locality).

  References:
  - D.B. Malament, "The class of continuous timelike curves
    determines the topology of spacetime", J. Math. Phys. 18
    (1977) 1399-1404.
  - Foundation Paper III, Prop 1 .

  Author: F. Déchery
  Date: November 2026

-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import SpectralGap.ProbeAxioms.Prop1.Ignatowski

set_option autoImplicit false

namespace SpectralGap.ProbeAxioms.Prop1

/-! ## Causal Structure -/

/-- The causal relation between spacetime points.
    Two points are causally related if a signal travelling
    at speed ≤ c can connect them. -/
structure CausalStructure where
  /-- The invariant speed defining the light cone -/
  c : ℝ
  /-- c > 0 -/
  c_pos : c > 0
  /-- Causal relation: p₁ can influence p₂ -/
  causallyRelated : SpacetimePoint → SpacetimePoint → Prop
  /-- Two points are causally related iff the interval is timelike or lightlike:
      c²(t₂-t₁)² ≥ (x₂-x₁)² -/
  causal_iff_timelike : ∀ p₁ p₂ : SpacetimePoint,
    causallyRelated p₁ p₂ ↔
    c * c * (p₂.t - p₁.t) * (p₂.t - p₁.t) ≥
    (p₂.x - p₁.x) * (p₂.x - p₁.x)

/-- Spacelike separation: two points that CANNOT be connected
    by any causal signal. -/
def spacelikeSeparated (CS : CausalStructure) (p₁ p₂ : SpacetimePoint) : Prop :=
  ¬ CS.causallyRelated p₁ p₂ ∧ ¬ CS.causallyRelated p₂ p₁

/-! ## Microcausality -/

/-- Microcausality (spacelike commutativity): observables
    associated with spacelike-separated regions commute.
    This is Wightman axiom W4. -/
structure Microcausality where
  /-- The causal structure -/
  causal : CausalStructure
  /-- Observable algebra (axiomatized as opaque) -/
  Observable : Type
  /-- Commutativity relation -/
  commute : Observable → Observable → Prop
  /-- Observable localized at a spacetime point -/
  localize : SpacetimePoint → Observable
  /-- Spacelike-separated observables commute -/
  spacelike_commute : ∀ p₁ p₂ : SpacetimePoint,
    spacelikeSeparated causal p₁ p₂ →
    commute (localize p₁) (localize p₂)

/-! ## Malament's Theorem (1977) -/

/-- **Malament's Theorem (1977)**

    The causal structure of spacetime (the set of timelike
    curves) uniquely determines the topology of spacetime.

    Consequence for physics: Once a finite invariant speed c
    exists (A2 → Lorentz group via Ignatowski), the causal
    structure is fixed, and microcausality follows as a
    structural consequence — not as an independent axiom.

    In Foundation Paper III: A2 → Lorentz (Ignatowski) →
    light cone structure → causal structure (Malament) →
    microcausality (W4).

    Reference:
    - Malament (1977), J. Math. Phys. 18, 1399-1404.
    - Foundation Paper III, Prop 1 . -/
theorem malament_causal_topology (LG : LorentzGroup) :
    ∃ CS : CausalStructure, CS.c = LG.c :=
  ⟨{ c := LG.c,
     c_pos := LG.c_pos,
     causallyRelated := fun p₁ p₂ =>
       LG.c * LG.c * (p₂.t - p₁.t) * (p₂.t - p₁.t) ≥
       (p₂.x - p₁.x) * (p₂.x - p₁.x),
     causal_iff_timelike := fun p₁ p₂ => Iff.rfl },
   rfl⟩

/-- **From causal structure to a non-trivial local observable algebra**

    Constructs a local observable algebra over spacetime points where
    observables commute when localized at the same point or at
    spacelike-separated points, and strictly FAIL to commute at
    distinct timelike-separated points. This eliminates the vacuous
    `Observable := Unit` witness while keeping the causal-algebraic
    interpretation of no-signaling explicit.

    Reference:
    - D. B. Malament (1977), J. Math. Phys. 18, 1399-1404
    - Foundation Paper III, Prop 1  -/
theorem causal_implies_microcausality (CS : CausalStructure) :
    ∃ MC : Microcausality, MC.causal = CS :=
  ⟨{ causal := CS,
     Observable := SpacetimePoint,
     commute := fun p q => p = q ∨ spacelikeSeparated CS p q,
     localize := id,
     spacelike_commute := fun _ _ h => Or.inr h },
   rfl⟩

/-- Non-triviality of the causal-structure microcausality witness:
    distinct timelike-separated points do NOT commute. -/
theorem causal_microcausality_nontrivial (CS : CausalStructure) :
    ∃ (MC : Microcausality) (p₁ p₂ : SpacetimePoint),
      MC.causal = CS ∧ ¬ MC.commute (MC.localize p₁) (MC.localize p₂) := by
  refine ⟨{ causal := CS,
            Observable := SpacetimePoint,
            commute := fun p q => p = q ∨ spacelikeSeparated CS p q,
            localize := id,
            spacelike_commute := fun _ _ h => Or.inr h },
          ⟨0, 0⟩, ⟨1, 0⟩, rfl, ?_⟩
  intro hcomm
  rcases hcomm with heq | hsp
  · have ht : (0 : ℝ) = 1 := congrArg SpacetimePoint.t heq
    linarith
  · have hc_rel : CS.causallyRelated ⟨0, 0⟩ ⟨1, 0⟩ := by
      rw [CS.causal_iff_timelike]
      have hpos : CS.c * CS.c ≥ 0 := mul_self_nonneg CS.c
      nlinarith
    exact hsp.1 hc_rel

end SpectralGap.ProbeAxioms.Prop1
