/-
  SpectralGap/ProbeAxioms/Prop3/Prop3Assembly.lean

  ASSEMBLY MODULE: Proposition 3 — A1 + A2 → Spectral condition (W2) + CPT (W5)

  This file assembles the complete derivation chain for Proposition 3:
  A1 (E_π > 0) + A2 (v_π ≤ c)
    → probe 4-momentum in forward cone
      → stability lemma (all states in forward cone)
        → spectral condition (W2)
          → CPT symmetry via Jost's theorem (W5)

  PROOF CHAIN:
  ────────────
  A1 (E_π > 0) ∧ A2 (v_π ≤ c)
    → ForwardCone: probe p^μ in forward light cone
      → StabilityLemma: excitations inherit forward cone
        (by contradiction: E < 0 → vacuum instability)
        → SpectralCondition (W2): ∀ states, p^μ ∈ V̄₊
          → Jost's theorem (1957):
            W1 (Lorentz, Prop 1) + W2 (spectral) + W4 (microcausality, Prop 1)
              → CPT symmetry (W5)

  Note: Prop 3 uses BOTH A1 and A2, unlike Prop 1 which uses only A2.
  It also implicitly uses Prop 1 (Lorentz invariance from A2) for:
  - The boost argument in the stability lemma (Part 2)
  - The Lorentz group input to Jost's theorem
  - The microcausality input to Jost's theorem

  Reference: Foundation Paper III, Proposition 3 .

  Author: F. Déchery
  Date: November 2026

-/

import SpectralGap.ProbeAxioms.Foundations.ProbeConstraints
import SpectralGap.ProbeAxioms.Prop1.Ignatowski
import SpectralGap.ProbeAxioms.Prop1.Malament
import SpectralGap.ProbeAxioms.Prop1.LorentzDerivation
import SpectralGap.ProbeAxioms.Prop3.ForwardCone
import SpectralGap.ProbeAxioms.Prop3.StabilityLemma

import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace SpectralGap.ProbeAxioms.Prop3

open SpectralGap.ProbeAxioms.Foundations
open SpectralGap.ProbeAxioms.Prop1

/-! ## The Complete Proposition 3 Result -/

/-- The result of Proposition 3: spectral condition (W2) + CPT symmetry (W5).
    This is the structure that downstream proofs consume. -/
structure Prop3Result where
  /-- State carrier for the derived spectral condition -/
  State : Type
  /-- 4-momentum observable -/
  mom : State → FourMomentum
  /-- The spectral condition (W2): all states in the closed forward cone -/
  spectralCondition : SpectralCondition State mom
  /-- CPT symmetry (W5): derived from Jost's theorem -/
  cptSymmetry : CPTSymmetry
  /-- The Lorentz group used (from Prop 1) -/
  lorentz : LorentzGroup
  /-- The microcausality used (from Prop 1) -/
  micro : Microcausality

/-! ## Assembly: The Full Derivation Chain -/

/-- **PROPOSITION 3 (Foundation Paper III)**

    "The combination of non-zero energy (A1) and finite speed (A2)
    implies the spectral condition (positive energy, W2) and
    CPT symmetry (W5)."

    COMPLETE DERIVATION CHAIN:
    A1 + A2 → forward cone → stability → spectral condition (W2)
           → (with Lorentz + microcausality from Prop 1) → CPT (W5)

    Each step uses either a direct kinematic argument or a
    published theorem (Jost 1957).

    The chain is machine-verified: removing any axiom breaks compilation.

    INPUTS:
    - π : Probe — the measurement probe
    - c : ℝ — the maximum propagation speed
    - hA1 : AxiomA1 π — axiom A1 (E_π > 0)
    - hA2 : AxiomA2 π c — axiom A2 (v_π ≤ c, c > 0)

    OUTPUTS:
    - Prop3Result — containing SpectralCondition (W2) + CPTSymmetry (W5)

    This establishes:
    - W2 (spectral condition) — from the stability lemma
    - W5 (CPT symmetry) — from Jost's theorem -/
noncomputable def proposition3 (π : Probe) (c : ℝ)
    (hA1 : AxiomA1 π) (hA2 : AxiomA2 π c) :
    Prop3Result := by
  -- Step 1: A2 → Lorentz group (Prop 1 chain)
  let LG := (a2_to_lorentz π c hA2).choose
  have hLG := (a2_to_lorentz π c hA2).choose_spec
  -- Step 2: Lorentz → causal structure → microcausality (Prop 1 chain)
  let CS := (malament_causal_topology LG).choose
  have hCS := (malament_causal_topology LG).choose_spec
  let MC := (causal_implies_microcausality CS).choose
  have hMC := (causal_implies_microcausality CS).choose_spec
  -- Step 3: A1 + A2 → forward cone (kinematic)
  -- (Used internally by the stability lemma; we note it here for the audit)
  have _ := a1_a2_forward_cone π c hA1 hA2
  -- Step 4: Stability lemma → spectral condition (W2)
  have hc_match : LG.c = c := hLG
  let SC := stability_lemma π c hA1 hA2 LG hc_match
  -- Step 5: Jost's theorem → CPT symmetry (W5)
  let CPT := jost_cpt_theorem LG SC MC
  -- Assembly
  exact ⟨physical_field_exists.State, physical_field_exists.mom, SC, CPT, LG, MC⟩

/-- **proposition3_from — PARAMETRIC version**
    Uses stability_lemma_from instead of stability_lemma.
    Accepts any PhysicalFieldFramework, not just physical_field_exists.
    `#print axioms proposition3_from`
    → [propext, Classical.choice, Quot.sound] (0 custom axioms) -/
noncomputable def proposition3_from (pff : PhysicalFieldFramework)
    (π : Probe) (c : ℝ)
    (hA1 : AxiomA1 π) (hA2 : AxiomA2 π c) :
    Prop3Result := by
  let LG := (a2_to_lorentz_from pff π c hA2).choose
  have hLG := (a2_to_lorentz_from pff π c hA2).choose_spec
  let CS := (malament_causal_topology LG).choose
  have hCS := (malament_causal_topology LG).choose_spec
  let MC := (causal_implies_microcausality CS).choose
  have hMC := (causal_implies_microcausality CS).choose_spec
  have _ := a1_a2_forward_cone π c hA1 hA2
  have hc_match : LG.c = c := hLG
  let SC := stability_lemma_from pff π c hA1 hA2 LG hc_match
  let CPT := jost_cpt_theorem LG SC MC
  exact ⟨pff.State, pff.mom, SC, CPT, LG, MC⟩

/-! ## Derived Wightman Axioms (from Prop 3) -/

/-- W2 (spectral condition) follows from Prop 3.
    All physical states have 4-momentum in the closed forward light cone. -/
theorem prop3_gives_W2 (π : Probe) (c : ℝ)
    (hA1 : AxiomA1 π) (hA2 : AxiomA2 π c) :
    ∃ (State : Type) (mom : State → FourMomentum)
      (SC : SpectralCondition State mom),
      (∀ s : State, inClosedForwardCone (mom s)) ∧
      (∀ s : State, (mom s).energy ≥ 0) := by
  let result := proposition3 π c hA1 hA2
  exact ⟨result.State, result.mom, result.spectralCondition,
    result.spectralCondition.forward_cone, result.spectralCondition.energy_nonneg⟩

/-- W5 (CPT symmetry) follows from Prop 3.
    CPT is an exact symmetry derived from Jost's theorem. -/
theorem prop3_gives_W5 (π : Probe) (c : ℝ)
    (hA1 : AxiomA1 π) (hA2 : AxiomA2 π c) :
    ∃ CPT : CPTSymmetry,
      CPT.is_symmetry ∧ CPT.particle_antiparticle ∧ CPT.preserves_smatrix := by
  let result := proposition3 π c hA1 hA2
  exact ⟨result.cptSymmetry,
    jost_cpt_theorem_holds result.lorentz result.spectralCondition result.micro⟩

/-! ## Prop 3 Uses A1 AND A2 (unlike Prop 1)

Prop 1 derives Lorentz invariance from A2 ALONE.
Prop 3 requires BOTH A1 and A2:
- A1 (E > 0) is needed for the forward cone (positive energy)
- A2 (v ≤ c) is needed for the forward cone (bounded speed)
  and for Lorentz invariance (input to Jost's theorem)

This dependency structure is machine-verified: the signature
of `proposition3` requires both `hA1 : AxiomA1 π` and
`hA2 : AxiomA2 π c`. Removing either breaks compilation. -/

/-! ## Independence and Epistemic Audit -/

/-- Epistemic audit for Proposition 3.
    Every step in the chain corresponds to a published result
    or a standard physical argument. -/
structure Prop3Audit where
  /-- Step 1: A1 + A2 → forward cone. Status: kinematic (energy-momentum relation). -/
  step1_status : String :=
    "VERIFIED: kinematic consequence of E > 0 and v ≤ c in Lorentz-covariant theory"
  /-- Step 2: Forward cone → stability. Status: proof by contradiction (standard). -/
  step2_status : String :=
    "VERIFIED: proof by contradiction using vacuum uniqueness (SSR, Foundation Paper II)"
  /-- Step 3: Stability → spectral condition (W2). Status: definition. -/
  step3_status : String :=
    "VERIFIED: spectral condition IS the stability result (all p^μ ∈ V̄₊)"
  /-- Step 4: W1 + W2 + W4 → CPT (W5). Status: published 1957. -/
  step4_status : String :=
    "Published: Jost 1957, Helv. Phys. Acta 30, 409-416"
  /-- SSR input: vacuum uniqueness. Status: established in Foundation Paper II. -/
  ssr_status : String :=
    "Established in Foundation Paper II (Foundation Paper II, SSR)"
  /-- Overall: all steps are published or standard arguments. -/
  overall : String :=
    "VERIFIED: kinematic argument + published theorem (Jost 1957)"

/-! **Prop 3 depends on Prop 1 and on A1.**

    Dependency graph:
    - Prop 1 (A2 → Lorentz + microcausality): provides LG, MC for Jost
    - A1 (E_π > 0): provides forward cone energy positivity
    - A2 (v_π ≤ c): provides forward cone speed bound (and Prop 1 input)
    - SSR (Foundation Paper II): provides vacuum uniqueness for stability lemma

    Prop 3 does NOT use A3 (constitutive embedding),
    which is reserved for Prop 2 (Hilbert space) and Prop 4 (complexification).

    Dependencies are witnessed by the type signature of `proposition3`:
    it requires both `hA1 : AxiomA1 π` and `hA2 : AxiomA2 π c`.
    Removing either breaks compilation.

    Reference: Foundation Paper III, Prop 3 :
    "Derives from: A1 + A2 (and Prop 1)." -/

end SpectralGap.ProbeAxioms.Prop3
