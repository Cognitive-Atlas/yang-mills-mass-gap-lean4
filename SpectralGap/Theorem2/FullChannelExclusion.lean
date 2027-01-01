/-
  SpectralGap/Theorem2/FullChannelExclusion.lean

  FULLY DERIVED CHANNEL EXCLUSION
  ════════════════════════════════

  All 5 no-go theorems assembled. Every no-go follows the
  Weinberg-Witten architecture:
  - Independently satisfiable physics component structures
  - Contradiction from CONJUNCTION via omega/linarith
  - Bridge to can_have_massless only in the corollary

  | Channel | Components                        | Tactic   | File                        |
  |---------|-----------------------------------|----------|-----------------------------| 
  | 0++     | GoldstoneBosonCount + PureYMGen   | omega    | GoldstoneTraceAnomaly.lean  |
  | 0-+     | MassFromTopology + MasslessConstr | linarith | HooftAnomaly.lean           |
  | J=1     | AdjointRep + ColorSinglet         | omega    | WeinbergVectorExclusion.lean|
  | J≥2     | AMB + EMT + ForwardLimit          | linarith | WeinbergWitten.lean         |
  | Δ=0→∃gb | OneParticleState (typed ∃)        | typed ∃  | HaagRuelleDecomposition.lean|

  Author: F. Déchery
  Date: November 2026

-/

import SpectralGap.Foundations.PhysicalAxioms
import SpectralGap.Theorem2.GoldstoneTraceAnomaly
import SpectralGap.Theorem2.HooftAnomaly
import SpectralGap.Theorem2.WeinbergVectorExclusion
import SpectralGap.Theorem2.WeinbergWitten
import SpectralGap.Theorem2.HaagRuelleDecomposition

set_option autoImplicit false

namespace SpectralGap.Theorem2.FullChannelExclusion

open SpectralGap.Foundations
open SpectralGap.Theorem2.GoldstoneTraceAnomaly
open SpectralGap.Theorem2.HooftAnomaly
open SpectralGap.Theorem2.WeinbergVectorExclusion
open SpectralGap.Theorem2.WeinbergWitten
open SpectralGap.Theorem2.HaagRuelleDecomposition

/-! ## ═══════════════════════════════════════════
    PART 1: Fully Derived Channel Exclusion
    (WW-style: all components satisfiable)
    ═══════════════════════════════════════════ -/

/-- **Fully Derived Channel Exclusion Hypotheses (v3 — WW-style)**

    Every physics component is an INDEPENDENTLY SATISFIABLE structure.
    The bridges connect `can_have_massless` to the physics structures.
    The contradictions are verified by omega/linarith. -/
structure FullyDerivedChannelExclusion (IsYM : YMTheoryData → Prop) where
  /-- Abstract predicate for channel membership -/
  can_have_massless : YMTheoryData → GlueballSpin → Prop

  -- ═══ HAAG-RUELLE (parametric SpectralDecomposition) ═══
  /-- Spectral decomposition with typed intermediate state -/
  spectral : SpectralDecomposition IsYM can_have_massless

  -- ═══ NO 0++ (Goldstone + pure YM, omega on ℕ) ═══
  /-- Pure YM: 0 global generators available (satisfiable) -/
  ym_generators : PureYMGeneratorCount
  /-- Bridge: massless 0++ in IsYM → Goldstone breaking bounded by available -/
  scalar_bridge : ∀ (T : YMTheoryData), IsYM T → T.wightman → T.non_trivial →
    can_have_massless T .scalar_pp →
    ∃ (gc : GoldstoneBosonCount), gc.n_broken ≤ ym_generators.n_available

  -- ═══ NO 0-+ ('t Hooft anomaly, linarith on ℝ) ═══
  /-- Topological susceptibility: χ_top > 0 (satisfiable) -/
  chi : TopologicalSusceptibility
  /-- Bridge: massless 0-+ in IsYM → mass contradiction -/
  pseudo_bridge : ∀ (T : YMTheoryData), IsYM T → T.wightman → T.non_trivial →
    can_have_massless T .pseudoscalar_mp →
    ∃ (mt : MassFromTopology) (mk : MasslessMassConstraint),
      mt.mass_squared = mk.mass_squared

  -- ═══ NO VECTOR (Weinberg 1964, omega on ℕ) ═══
  /-- Adjoint representation of gauge group (satisfiable) -/
  adjoint : AdjointRepresentation
  /-- Singlet representation (satisfiable) -/
  singlet : ColorSingletConstraint
  /-- Bridge: massless vector in IsYM → dimension equality -/
  vector_bridge : ∀ (T : YMTheoryData), IsYM T → T.wightman → T.non_trivial →
    can_have_massless T .vector →
    adjoint.dim = singlet.dim

  -- ═══ NO HIGHER (Weinberg-Witten 1980, linarith on ℝ) ═══
  /-- Angular momentum barrier (satisfiable) -/
  amb : AngularMomentumBarrier
  /-- YM energy-momentum tensor (satisfiable) -/
  ym_Tmunu : EnergyMomentumTensor
  /-- T^μν is conserved -/
  ym_Tmunu_conserved : ym_Tmunu.conserved
  /-- T^μν is Lorentz covariant -/
  ym_Tmunu_lorentz : ym_Tmunu.lorentz_covariant
  /-- T^μν is gauge-invariant -/
  ym_Tmunu_gauge_inv : ym_Tmunu.gauge_invariant
  /-- Bridge: massless J≥2 glueball in IsYM → particle state in amb.in_spectrum T -/
  glueball_to_state : ∀ (T : YMTheoryData), IsYM T →
    ∀ (J : ℕ) (hJ : J ≥ 2),
    can_have_massless T (.higher J hJ) →
    ∃ (s : MasslessParticleState) (fl : ForwardLimitConstraint s),
      amb.in_spectrum T s ∧ s.spin = J

/-! ## ═══════════════════════════════════════════
    PART 2: Individual Derivations
    ═══════════════════════════════════════════ -/

/-- Derive haag_ruelle (typed ∃) -/
theorem derive_haag_ruelle {IsYM : YMTheoryData → Prop}
    (F : FullyDerivedChannelExclusion IsYM)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial)
    (hgap : T.gap = 0) :
    ∃ s : GlueballSpin, F.can_have_massless T s :=
  haag_ruelle_decomposition F.spectral T hym hw hnt hgap

/-- Derive no_0pp (omega on ℕ: n_broken > 0 ∧ n_broken ≤ 0) -/
theorem derive_no_0pp {IsYM : YMTheoryData → Prop}
    (F : FullyDerivedChannelExclusion IsYM)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial) :
    ¬ F.can_have_massless T .scalar_pp :=
  no_massless_scalar_glueball F.ym_generators F.can_have_massless
    F.scalar_bridge T hym hw hnt

/-- Derive no_0mp (linarith on ℝ: m² > 0 ∧ m² = 0) -/
theorem derive_no_0mp {IsYM : YMTheoryData → Prop}
    (F : FullyDerivedChannelExclusion IsYM)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial) :
    ¬ F.can_have_massless T .pseudoscalar_mp :=
  no_massless_pseudoscalar_glueball F.chi F.can_have_massless
    F.pseudo_bridge T hym hw hnt

/-- Derive no_vector (omega on ℕ: dim ≥ 3 ∧ dim = 1) -/
theorem derive_no_vector {IsYM : YMTheoryData → Prop}
    (F : FullyDerivedChannelExclusion IsYM)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial) :
    ¬ F.can_have_massless T .vector :=
  no_massless_vector_glueball F.adjoint F.singlet F.can_have_massless
    F.vector_bridge T hym hw hnt

/-- Derive no_higher (linarith on ℝ: energy = 0 ∧ energy > 0) -/
theorem derive_no_higher {IsYM : YMTheoryData → Prop}
    (F : FullyDerivedChannelExclusion IsYM)
    (T : YMTheoryData) (hym : IsYM T) (_hw : T.wightman) (_hnt : T.non_trivial)
    (J : ℕ) (hJ : J ≥ 2) :
    ¬ F.can_have_massless T (.higher J hJ) := by
  intro h_exists
  obtain ⟨s, fl, hs_spec, hs_spin⟩ := F.glueball_to_state T hym J hJ h_exists
  have hJ_spin : s.spin ≥ 2 := by omega
  exact weinberg_witten_no_higher_spin F.amb T s hs_spec hJ_spin F.ym_Tmunu
    F.ym_Tmunu_conserved F.ym_Tmunu_lorentz F.ym_Tmunu_gauge_inv fl

/-! ## ═══════════════════════════════════════════
    PART 3: Assembly → ChannelExclusionHypotheses
    ═══════════════════════════════════════════ -/

/-- **BRIDGE: Fully Derived → ChannelExclusionHypotheses** -/
def fully_derived_channel_exclusion {IsYM : YMTheoryData → Prop}
    (F : FullyDerivedChannelExclusion IsYM) :
    ChannelExclusionHypotheses IsYM where
  can_have_massless := F.can_have_massless
  haag_ruelle := derive_haag_ruelle F
  no_0pp := derive_no_0pp F
  no_0mp := derive_no_0mp F
  no_vector := derive_no_vector F
  no_higher := derive_no_higher F

/-- Constructive joint consistency witness for `FullyDerivedChannelExclusion`
    with zero custom axioms (proving all 15 components + `IsYM` domain
    are mutually consistent). -/
theorem consistency_fully_derived :
    ∃ IsYM : YMTheoryData → Prop,
      (∃ T : YMTheoryData, IsYM T ∧ T.wightman ∧ T.non_trivial) ∧
      Nonempty (FullyDerivedChannelExclusion IsYM) := by
  let SampleYM : YMTheoryData → Prop := fun T => T.casimir = 2 ∧ T.gap = 1
  let T₁ : YMTheoryData := {
    casimir := 2
    casimir_pos := by norm_num
    wightman_axioms := concreteWightman 1 one_pos
    non_trivial_data := concreteNonTrivial 2
    gap := 1
    gap_nonneg := fun _ => zero_le_one
  }
  refine ⟨SampleYM, ⟨T₁, ⟨rfl, rfl⟩, concreteWightman_satisfied 1 one_pos,
    concreteNonTrivial_valid 2 (by norm_num)⟩, ?_⟩
  exact ⟨{
    can_have_massless := fun _ _ => False
    spectral := {
      in_spectrum := fun _ _ => False
      zero_gap_implies_massless := fun _ hYM _ _ hgap => by
        have : (1 : ℝ) = 0 := hYM.2.symm.trans hgap
        norm_num at this
      state_implies_channel := fun _ _ _ h_spec _ => False.elim h_spec
    }
    ym_generators := {
      n_available := 0
      n_available_zero := rfl
      beta_negative := ⟨-11, by linarith⟩
    }
    scalar_bridge := fun _ _ _ _ h => False.elim h
    chi := { chi_top := 1, chi_positive := one_pos }
    pseudo_bridge := fun _ _ _ _ h => False.elim h
    adjoint := { dim := 3, dim_ge_3 := by omega }
    singlet := { dim := 1, dim_eq_1 := rfl }
    vector_bridge := fun _ _ _ _ h => False.elim h
    amb := { in_spectrum := fun _ s => s.spin < 2, barrier := fun _ _ h hJ => by omega }
    ym_Tmunu := ym_energy_momentum_tensor
    ym_Tmunu_conserved := ym_energy_momentum_conserved
    ym_Tmunu_lorentz := ym_energy_momentum_lorentz_covariant
    ym_Tmunu_gauge_inv := ym_energy_momentum_gauge_invariant
    glueball_to_state := fun _ _ _ _ h => False.elim h
  }⟩

end SpectralGap.Theorem2.FullChannelExclusion
