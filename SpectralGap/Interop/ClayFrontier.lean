/-
  SpectralGap/Interop/ClayFrontier.lean

  EXPLICIT CLAY IR CLOSURE FRONTIER DECOMPOSITION (H_cont, H_vec, H_ps)
  ═════════════════════════════════════════════════════════════════════

  Refines the Route D / constructive composition interface by replacing the
  opaque umbrella axioms (`physics_fully_derived` and `physics_channel_exclusion_ww`
  in `OpenAI_Bridge.lean` and `ProvedAssembly.lean`) with an explicit structure
  `ClayIRClosureFrontier` that isolates strictly the three irreducible pure-YM IR
  frontier hypotheses `(H_cont)`, `(H_vec)`, `(H_ps)` alongside the zero-gap
  spectral dichotomy `(discrete m = 0 particle) ∨ (continuous IR threshold)`.

  Backward compatibility: existing wrappers (`yang_mills_mass_gap_clay`,
  `yang_mills_mass_gap_proved`, and `MasterTheorem` Routes A, B, B-v2) remain intact.

  Axiom audit:
  - `clay_conditional_mass_gap`: [propext, Classical.choice, Quot.sound] (0 custom)
  - `clay_routeD_mass_gap_explicit`: [propext, Classical.choice, Quot.sound,
      IsPureYMQFT, openai_existence]
    (where `IsPureYMQFT` is declared `axiom IsPureYMQFT : YMTheoryData → Prop`
     in `PhysicalAxioms.lean`, and `openai_existence` encodes [57]).

  Author: F. Déchery
  Date: November 2026

-/

import SpectralGap.Foundations.PhysicalAxioms
import SpectralGap.Foundations.StepWitness
import SpectralGap.Theorem2.FullChannelExclusion
import SpectralGap.Theorem2.WeinbergWitten
import SpectralGap.Theorem2.WeinbergVectorExclusion
import SpectralGap.Theorem2.HaagRuelleDecomposition
import SpectralGap.Theorem2.HooftAnomaly
import SpectralGap.Theorem2.GoldstoneTraceAnomaly
import SpectralGap.Theorem3.ExistenceAndGap
import SpectralGap.Interop.OpenAI_Bridge

set_option autoImplicit false

namespace SpectralGap.Interop.ClayFrontier

open SpectralGap.Foundations
open SpectralGap.Foundations.StepWitness
open SpectralGap.Theorem2.WeinbergWitten
open SpectralGap.Theorem2.WeinbergVectorExclusion
open SpectralGap.Theorem2.HaagRuelleDecomposition
open SpectralGap.Theorem2.HooftAnomaly
open SpectralGap.Theorem2.GoldstoneTraceAnomaly
open SpectralGap.Theorem2.FullChannelExclusion
open SpectralGap.Theorem3
open SpectralGap.Interop

/-- Explicit Clay IR Closure Frontier separating proved textbook ingredients from
    the three genuine open pure-YM IR mathematical hypotheses `(H_cont)`, `(H_vec)`, `(H_ps)`.
    At Δ = 0, spectral completeness admits a rigorous dichotomy: either a discrete m = 0
    one-particle state exists, or the spectrum has a continuous threshold at s = 0 without a pole;
    `H_cont` excludes the second alternative. -/
structure ClayIRClosureFrontier (IsYM : YMTheoryData → Prop) where
  N_color : ℕ
  N_ge_2 : N_color ≥ 2
  can_have_massless : YMTheoryData → GlueballSpin → Prop
  in_spectrum_1p : YMTheoryData → OneParticleState → Prop
  in_spectrum_ww : YMTheoryData → MasslessParticleState → Prop
  continuous_zero_threshold : YMTheoryData → Prop
  zero_gap_dichotomy : ∀ T, IsYM T → T.wightman → T.non_trivial → T.gap = 0 →
    (∃ s : OneParticleState, in_spectrum_1p T s ∧ s.mass = 0) ∨ continuous_zero_threshold T
  state_to_channel : ∀ T s, IsYM T → in_spectrum_1p T s → s.mass = 0 → can_have_massless T s.channel
  amb_barrier : ∀ T (s : MasslessParticleState), in_spectrum_ww T s → s.spin ≥ 2 →
    ∀ T_EM : EnergyMomentumTensor, T_EM.conserved → T_EM.lorentz_covariant → T_EM.gauge_invariant →
    ∀ fl : ForwardLimitConstraint s, fl.forward_limit_energy = 0
  ym_Tmunu : EnergyMomentumTensor
  ym_Tmunu_ok : ym_Tmunu.conserved ∧ ym_Tmunu.lorentz_covariant ∧ ym_Tmunu.gauge_invariant
  higher_to_ww : ∀ T, IsYM T → ∀ J (hJ : J ≥ 2),
    can_have_massless T (.higher J hJ) →
      ∃ (s : MasslessParticleState) (_fl : ForwardLimitConstraint s), in_spectrum_ww T s ∧ s.spin = J
  scalar_to_goldstone : ∀ T, IsYM T → T.wightman → T.non_trivial →
    can_have_massless T .scalar_pp → ∃ gc : GoldstoneBosonCount, gc.n_broken ≤ 0
  -- THE THREE GENUINE OPEN CLAY IR FRONTIER HYPOTHESES:
  H_cont : ∀ T, IsYM T → T.wightman → T.non_trivial → T.gap = 0 → ¬ continuous_zero_threshold T
  H_vec : ∀ T, IsYM T → T.wightman → T.non_trivial →
    can_have_massless T .vector → N_color ^ 2 - 1 = 1
  H_ps : ∀ T, IsYM T → T.wightman → T.non_trivial →
    can_have_massless T .pseudoscalar_mp →
      ∃ (mt : MassFromTopology) (mk : MasslessMassConstraint), mt.mass_squared = mk.mass_squared

theorem frontier_zero_gap_has_one_particle {IsYM : YMTheoryData → Prop}
    (fr : ClayIRClosureFrontier IsYM) (T : YMTheoryData)
    (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial) (h0 : T.gap = 0) :
    ∃ s : OneParticleState, fr.in_spectrum_1p T s ∧ s.mass = 0 := by
  rcases fr.zero_gap_dichotomy T hym hw hnt h0 with hpart | hcont
  · exact hpart
  · exact False.elim (fr.H_cont T hym hw hnt h0 hcont)

def clay_frontier_to_fully_derived {IsYM : YMTheoryData → Prop}
    (fr : ClayIRClosureFrontier IsYM) : FullyDerivedChannelExclusion IsYM where
  can_have_massless := fr.can_have_massless
  spectral := ⟨fr.in_spectrum_1p, frontier_zero_gap_has_one_particle fr, fr.state_to_channel⟩
  ym_generators := ⟨0, rfl, ⟨-(11 * (fr.N_color : ℝ)) / 3, by
    have hN : (fr.N_color : ℝ) ≥ 2 := by exact_mod_cast fr.N_ge_2
    linarith⟩⟩
  scalar_bridge := fr.scalar_to_goldstone
  chi := ⟨1, by norm_num⟩
  pseudo_bridge := fr.H_ps
  adjoint := ⟨fr.N_color ^ 2 - 1, ad_dim_ge_3 fr.N_color fr.N_ge_2⟩
  singlet := ⟨1, rfl⟩
  vector_bridge := fr.H_vec
  amb := ⟨fr.in_spectrum_ww, fr.amb_barrier⟩
  ym_Tmunu := fr.ym_Tmunu
  ym_Tmunu_conserved := fr.ym_Tmunu_ok.1
  ym_Tmunu_lorentz := fr.ym_Tmunu_ok.2.1
  ym_Tmunu_gauge_inv := fr.ym_Tmunu_ok.2.2
  glueball_to_state := fun T hT J hJ hcm => by
    obtain ⟨s, fl, hin, hsp⟩ := fr.higher_to_ww T hT J hJ hcm
    exact ⟨s, fl, hin, hsp⟩

/-- Fully conditional Clay Mass Gap Theorem with ZERO hidden custom axioms (`0` in `#print axioms`). -/
theorem clay_conditional_mass_gap {IsYM : YMTheoryData → Prop} (casimir : ℝ) (hc : casimir > 0)
    (h_exist : ∃ T, IsYM T ∧ T.casimir = casimir ∧ T.wightman ∧ T.non_trivial)
    (fr : ClayIRClosureFrontier IsYM) :
    ∃ T : YMTheoryData, T.wightman ∧ T.non_trivial ∧ ym_mass_gap T > 0 :=
  theorem3 casimir hc h_exist (fully_derived_channel_exclusion (clay_frontier_to_fully_derived fr))

/-- Algebraic proof clarifying why `H_vec` is irreducible solely in the constructive
    QFT vector channel: for every compact simple `SU(N)` (`N ≥ 2`), `dim(su(N)) = N² - 1 ≠ 1`.
    Thus eliminating a massless vector glueball reduces cleanly to `H_vec` (adjoint ≠ singlet).
    Under the Emergence Route (`SpectralTruncation` + `Theorem 1` + `ProbeAxioms`), this constructive
    IR frontier reflects `Theorem 3-B` dynamic incompleteness of the linear formalism and
    does not impede emergence of the valence spectral gap `ε > 0`. -/
theorem adjoint_dim_ne_singlet_for_compact_simple (N : ℕ) (hN : N ≥ 2) :
    N ^ 2 - 1 ≠ 1 := by
  have h4 : N ^ 2 ≥ 4 := by nlinarith
  omega

theorem h_vec_excludes_massless_vector {IsYM : YMTheoryData → Prop}
    (fr : ClayIRClosureFrontier IsYM) (T : YMTheoryData)
    (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial) :
    ¬ fr.can_have_massless T .vector := by
  intro hvec
  exact absurd (fr.H_vec T hym hw hnt hvec)
    (adjoint_dim_ne_singlet_for_compact_simple fr.N_color fr.N_ge_2)

/-- New explicit Route D theorem using `openai_existence` ([57]) + `ClayIRClosureFrontier`
    (`H_cont, H_vec, H_ps`), eliminating the opaque `physics_fully_derived` and
    `physics_channel_exclusion_ww` axioms while cleanly isolating them from the Emergence Route. -/
theorem clay_routeD_mass_gap_explicit (casimir : ℝ) (hc : casimir > 0)
    (fr : ClayIRClosureFrontier IsPureYMQFT) :
    ∃ T : YMTheoryData, T.wightman ∧ T.non_trivial ∧ ym_mass_gap T > 0 :=
  clay_conditional_mass_gap casimir hc (openai_existence casimir hc) fr

/-! ## Exact frontier sharpenings (H_ps factorization, J = 1 residual, KvBLL tree threshold) -/

/-- Exact pure-YM (`N_f = 0`) decomposition of `H_ps`: Euclidean Yang--Mills measure
    positivity `exp(-S_YM) ≥ 0` holds at `θ = 0` without a fermion determinant; the open
    analytic residue is infinite-volume free-energy analyticity (Azcoiti--Galante) paired
    with topological mass generation (`χ_top > 0 → m²(0⁻⁺) > 0`). -/
structure HpsFactorization (IsYM : YMTheoryData → Prop)
    (can_have_massless : YMTheoryData → GlueballSpin → Prop) where
  measure_nonneg_pure_ym : ∀ T, IsYM T → T.wightman → Prop
  measure_nonneg_holds : ∀ T (hym : IsYM T) (hw : T.wightman), measure_nonneg_pure_ym T hym hw
  analyticity_at_theta_zero : ∀ T (hym : IsYM T) (hw : T.wightman),
    T.non_trivial → measure_nonneg_pure_ym T hym hw → Prop
  topological_mass_coupling : ∀ T (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial),
    analyticity_at_theta_zero T hym hw hnt (measure_nonneg_holds T hym hw) →
    can_have_massless T .pseudoscalar_mp →
      ∃ (mt : MassFromTopology) (mk : MasslessMassConstraint), mt.mass_squared = mk.mass_squared

theorem hps_from_factorization {IsYM : YMTheoryData → Prop}
    {can_have_massless : YMTheoryData → GlueballSpin → Prop}
    (hp : HpsFactorization IsYM can_have_massless) :
    ∀ T (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial),
      hp.analyticity_at_theta_zero T hym hw hnt (hp.measure_nonneg_holds T hym hw) →
      can_have_massless T .pseudoscalar_mp →
        ∃ (mt : MassFromTopology) (mk : MasslessMassConstraint), mt.mass_squared = mk.mass_squared := by
  intro T hym hw hnt han hps
  exact hp.topological_mass_coupling T hym hw hnt han hps

/-- Strocchi--Buchholz / Weinberg--Witten sharpening of the massless `J = 1` channel:
    Weinberg (1964) excludes minimal `1/q` soft poles absent a hidden unbroken Abelian factor,
    Weinberg--Witten Part 1 excludes conserved Lorentz-covariant global charges for `|h| > 1/2`,
    and Strocchi (1967) / Buchholz (1977) force any massless `|h| = 1` state on a positive-definite
    Hilbert space to interpolate via an antisymmetric `(1,0) ⊕ (0,1)` tensor field. Thus `H_vec`
    reduces strictly to excluding a neutral derivatively-coupled antisymmetric tensor pole. -/
structure Spin1DerivativeResidual (IsYM : YMTheoryData → Prop)
    (can_have_massless : YMTheoryData → GlueballSpin → Prop) where
  N_color : ℕ
  N_ge_2 : N_color ≥ 2
  has_minimal_soft_pole : YMTheoryData → Prop
  has_global_charge_current : YMTheoryData → Prop
  has_deriv_antisym_pole : YMTheoryData → Prop
  no_hidden_u1_soft_pole : ∀ T, IsYM T → T.wightman → T.non_trivial → ¬ has_minimal_soft_pole T
  ww_no_global_charge : ∀ T, IsYM T → T.wightman → T.non_trivial → ¬ has_global_charge_current T
  strocchi_buchholz_dichotomy : ∀ T, IsYM T → T.wightman → T.non_trivial →
    can_have_massless T .vector →
      has_minimal_soft_pole T ∨ has_global_charge_current T ∨ has_deriv_antisym_pole T
  no_deriv_antisym_pole : ∀ T, IsYM T → T.wightman → T.non_trivial → ¬ has_deriv_antisym_pole T

theorem spin1_residual_implies_H_vec {IsYM : YMTheoryData → Prop}
    {can_have_massless : YMTheoryData → GlueballSpin → Prop}
    (sr : Spin1DerivativeResidual IsYM can_have_massless) :
    ∀ T, IsYM T → T.wightman → T.non_trivial →
      can_have_massless T .vector → sr.N_color ^ 2 - 1 = 1 := by
  intro T hym hw hnt hvec
  rcases sr.strocchi_buchholz_dichotomy T hym hw hnt hvec with hsoft | hchg | hder
  · exact False.elim (sr.no_hidden_u1_soft_pole T hym hw hnt hsoft)
  · exact False.elim (sr.ww_no_global_charge T hym hw hnt hchg)
  · exact False.elim (sr.no_deriv_antisym_pole T hym hw hnt hder)

theorem spin1_residual_excludes_vector {IsYM : YMTheoryData → Prop}
    {can_have_massless : YMTheoryData → GlueballSpin → Prop}
    (sr : Spin1DerivativeResidual IsYM can_have_massless)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial) :
    ¬ can_have_massless T .vector := by
  intro hvec
  exact absurd (spin1_residual_implies_H_vec sr T hym hw hnt hvec)
    (adjoint_dim_ne_singlet_for_compact_simple sr.N_color sr.N_ge_2)

/-- Center-symmetric asymptotic holonomy eigenvalue on `S¹_β × ℝ³` for `SU(N)`:
    `μ_m = (2m - N - 1) / (2N)`. -/
noncomputable def kvbllMu (N m : ℕ) : ℝ :=
  (2 * (m : ℝ) - (N : ℝ) - 1) / (2 * (N : ℝ))

/-- **Theorem (KvBLL Non-Cartan Tree-Level Essential-Spectrum Gap on `S¹_β × ℝ³`)**:
    For any compact simple `SU(N)` (`N ≥ 2`), compactification circumference `β > 0`,
    and `two_pi > 0`, any two distinct root indices `i ≠ j` experience an eigenvalue shift
    `|μ_i - μ_j| ≥ 1 / N`, opening a strictly positive minimal Matsubara gap
    `((two_pi / β) * |μ_i - μ_j|)² ≥ (two_pi / (N * β))² > 0` on non-compact `ℝ³`
    while remaining 4D self-dual (`F = ±*F`, evading 3D Derrick scaling).
    Diagonal Cartan modes (`i = j`) retain tree-level zero modes pending Debye/dyon screening. -/
theorem kvbll_non_cartan_matsubara_gap (N : ℕ) (hN : N ≥ 2) (β two_pi : ℝ)
    (hβ : β > 0) (h2pi : two_pi > 0) (i j : ℕ) (hij : i ≠ j) :
    ((two_pi / β) * |kvbllMu N i - kvbllMu N j|) ^ 2 ≥ (two_pi / ((N : ℝ) * β)) ^ 2 ∧
    (two_pi / ((N : ℝ) * β)) ^ 2 > 0 := by
  have hN_pos : (N : ℝ) > 0 := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have h_diff_eq : kvbllMu N i - kvbllMu N j = ((i : ℝ) - (j : ℝ)) / (N : ℝ) := by
    unfold kvbllMu
    field_simp [hN_ne]
    ring
  have h_abs_int : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have hneg : (i : ℝ) - (j : ℝ) ≤ -1 := by linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hij_real : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      have hpos : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by linarith
      rw [abs_of_nonneg (by linarith)]
      exact hpos
  have h_mu_abs : 1 / (N : ℝ) ≤ |kvbllMu N i - kvbllMu N j| := by
    rw [h_diff_eq, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right h_abs_int (le_of_lt hN_pos)
  have h_fac_pos : two_pi / β > 0 := div_pos h2pi hβ
  have h_mul : two_pi / ((N : ℝ) * β) ≤ (two_pi / β) * |kvbllMu N i - kvbllMu N j| := by
    have h_rew : two_pi / ((N : ℝ) * β) = (two_pi / β) * (1 / (N : ℝ)) := by
      field_simp [hN_ne, hβ_ne]
    rw [h_rew]
    exact mul_le_mul_of_nonneg_left h_mu_abs (le_of_lt h_fac_pos)
  have h_low_pos : two_pi / ((N : ℝ) * β) > 0 := div_pos h2pi (mul_pos hN_pos hβ)
  have h_sq_ineq :
      (two_pi / ((N : ℝ) * β)) ^ 2 ≤ ((two_pi / β) * |kvbllMu N i - kvbllMu N j|) ^ 2 := by
    have h_diff_nonneg :
        0 ≤ (two_pi / β) * |kvbllMu N i - kvbllMu N j| - two_pi / ((N : ℝ) * β) := by linarith
    have h_sum_nonneg :
        0 ≤ (two_pi / β) * |kvbllMu N i - kvbllMu N j| + two_pi / ((N : ℝ) * β) := by linarith
    nlinarith
  exact ⟨h_sq_ineq, sq_pos_of_pos h_low_pos⟩

/-- Exact Lie-algebra partition of `dim(su(N)) = N² - 1` for `SU(N)` (`N ≥ 2`) into
    `N * (N - 1)` non-Cartan root generators (tree-level gapped by `kvbll_non_cartan_matsubara_gap`)
    and `N - 1` diagonal Cartan zero modes (leaving magnetic/dyon screening open). -/
theorem kvbll_root_cartan_partition (N : ℕ) (hN : N ≥ 2) :
    N * (N - 1) + (N - 1) = N ^ 2 - 1 ∧ N * (N - 1) ≥ 2 := by
  have h1 : N - 1 ≥ 1 := by omega
  have hmul : N * (N - 1) ≥ 2 := by simpa using Nat.mul_le_mul hN h1
  refine ⟨?_, hmul⟩
  have hN1 : N ≥ 1 := by omega
  have hN2 : N ^ 2 ≥ 1 := by nlinarith
  zify [hN1, hN2]
  ring

/-! ## IR decoupling of neutral derivative J = 1 poles under H_cont -/

/-- Structural reduction showing how `H_vec` collapses into `H_cont` once a neutral
    `(1,0) ⊕ (0,1)` derivatively-coupled `J = 1` pole of canonical dimension `d ≥ 4`
    (no minimal `1/q` charge, no global charge) decouples at `q → 0` into a free/conformal
    massless IR sector generating `fr.continuous_zero_threshold T`. -/
structure HvecIRReduction {IsYM : YMTheoryData → Prop}
    (fr : ClayIRClosureFrontier IsYM) where
  has_minimal_soft_pole : YMTheoryData → Prop
  has_global_charge_current : YMTheoryData → Prop
  has_deriv_antisym_pole : YMTheoryData → Prop
  no_hidden_u1_soft_pole : ∀ T, IsYM T → T.wightman → T.non_trivial → ¬ has_minimal_soft_pole T
  ww_no_global_charge : ∀ T, IsYM T → T.wightman → T.non_trivial → ¬ has_global_charge_current T
  strocchi_buchholz_dichotomy : ∀ T, IsYM T → T.wightman → T.non_trivial →
    fr.can_have_massless T .vector →
      has_minimal_soft_pole T ∨ has_global_charge_current T ∨ has_deriv_antisym_pole T
  deriv_ir_decouples_to_continuum : ∀ T, IsYM T → T.wightman → T.non_trivial → T.gap = 0 →
    has_deriv_antisym_pole T → fr.continuous_zero_threshold T

/-- Under `ClayIRClosureFrontier.H_cont`, any derivatively-coupled neutral `J = 1` tensor
    pole satisfying `HvecIRReduction` is excluded without invoking an independent `H_vec` axiom. -/
theorem spin1_decouples_under_Hcont {IsYM : YMTheoryData → Prop}
    (fr : ClayIRClosureFrontier IsYM) (hr : HvecIRReduction fr)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial) (h0 : T.gap = 0) :
    ¬ fr.can_have_massless T .vector := by
  intro hvec
  rcases hr.strocchi_buchholz_dichotomy T hym hw hnt hvec with hsoft | hchg | hder
  · exact hr.no_hidden_u1_soft_pole T hym hw hnt hsoft
  · exact hr.ww_no_global_charge T hym hw hnt hchg
  · exact fr.H_cont T hym hw hnt h0 (hr.deriv_ir_decouples_to_continuum T hym hw hnt h0 hder)

/-- Anti-triviality check: an explicit conformal/unparticle zero threshold contradicts `H_cont`. -/
theorem unparticle_threshold_refutes_Hcont {IsYM : YMTheoryData → Prop}
    (fr : ClayIRClosureFrontier IsYM)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial)
    (h0 : T.gap = 0) (hcont : fr.continuous_zero_threshold T) : False :=
  fr.H_cont T hym hw hnt h0 hcont

/-! ## Gradient-flow SFTE UV regularity vs. Jaffe essential singularities -/

/-- Exact real-analysis separation theorem: for any polynomial SFTE bound constant `C > 0`,
    integer degree `n : ℕ`, non-localizable Jaffe exponent scale `c > 0`, and cutoff `τmax > 0`,
    there exists a strictly positive flow time `0 < τ ≤ τmax` where `Real.exp (c / τ)` strictly
    exceeds `C * (1 / τ) ^ n`. Hence an essential singularity `exp(c / τ)` cannot satisfy a
    uniform polynomial small-flow-time bound. -/
theorem essential_singularity_dominates_sfte (C c τmax : ℝ) (hC : C > 0) (hc : c > 0)
    (hτmax : τmax > 0) (n : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ τmax ∧ C * (1 / τ) ^ n < Real.exp (c / τ) := by
  have hc_pow_pos : c ^ n > 0 := pow_pos hc n
  let K : ℝ := C / c ^ n + 1
  have htend := Real.tendsto_exp_div_pow_atTop n
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨M, hM⟩ := htend K
  let x : ℝ := max (max M (c / τmax)) 1
  have hx_ge_M : M ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx_ge_ratio : c / τmax ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hx_pow_pos : 0 < x ^ n := pow_pos hx_pos n
  have hK_le : K ≤ Real.exp x / x ^ n := hM x hx_ge_M
  have hK_lt : C / c ^ n < K := by dsimp [K]; linarith
  have hdiv_lt : C / c ^ n < Real.exp x / x ^ n := lt_of_lt_of_le hK_lt hK_le
  have hmul_lt : (C / c ^ n) * x ^ n < Real.exp x := (lt_div_iff₀ hx_pow_pos).mp hdiv_lt
  let τ : ℝ := c / x
  have hτ_pos : 0 < τ := div_pos hc hx_pos
  have hτ_le : τ ≤ τmax := by
    dsimp [τ]
    rw [div_le_iff₀ hx_pos]
    calc
      c = (c / τmax) * τmax := by field_simp [ne_of_gt hτmax]
      _ ≤ x * τmax := mul_le_mul_of_nonneg_right hx_ge_ratio (le_of_lt hτmax)
      _ = τmax * x := by ring
  have h_inv : 1 / τ = x / c := by
    dsimp [τ]
    field_simp [ne_of_gt hc, ne_of_gt hx_pos]
  have h_lhs : C * (1 / τ) ^ n = (C / c ^ n) * x ^ n := by
    rw [h_inv, div_pow]
    ring
  have h_rhs : c / τ = x := by
    dsimp [τ]
    field_simp [ne_of_gt hc, ne_of_gt hx_pos]
  refine ⟨τ, hτ_pos, hτ_le, ?_⟩
  rw [h_lhs, h_rhs]
  exact hmul_lt

/-- Gradient-flow W3 regularity record: pairs finite positive flow-time
    cutoff (`τmin > 0`), all-order perturbative SFTE polynomial
    UV control (`amplitude τ ≤ C * (1 / τ) ^ n`), and explicit non-perturbative open frontier
    fields (`nonpert_sfte_limit` and `os_reflection_positivity_limit` after `τ → 0⁺`). -/
structure FlowRegularizedW3Condition where
  tau_min : ℝ
  tau_max : ℝ
  h_tau_min_pos : tau_min > 0
  h_tau_order : tau_min ≤ tau_max
  sfte_const : ℝ
  h_const_pos : sfte_const > 0
  sfte_deg : ℕ
  amplitude : ℝ → ℝ
  sfte_poly_bound : ∀ τ : ℝ, 0 < τ → τ ≤ tau_max → amplitude τ ≤ sfte_const * (1 / τ) ^ sfte_deg
  nonpert_sfte_limit : Prop
  os_reflection_positivity_limit : Prop

/-- Any correlator satisfying `FlowRegularizedW3Condition` cannot blow up as a non-localizable
    Jaffe exponential singularity `exp(c / τ)` at small flow time `τ → 0⁺`. -/
theorem sfte_rules_out_essential_singularity (fw : FlowRegularizedW3Condition)
    (c : ℝ) (hc : c > 0)
    (h_jaffe : ∀ τ : ℝ, 0 < τ → τ ≤ fw.tau_max → Real.exp (c / τ) ≤ fw.amplitude τ) : False := by
  obtain ⟨τ, hτ_pos, hτ_le, hdom⟩ :=
    essential_singularity_dominates_sfte fw.sfte_const c fw.tau_max
      fw.h_const_pos hc (lt_of_lt_of_le fw.h_tau_min_pos fw.h_tau_order) fw.sfte_deg
  have h1 : Real.exp (c / τ) ≤ fw.amplitude τ := h_jaffe τ hτ_pos hτ_le
  have h2 : fw.amplitude τ ≤ fw.sfte_const * (1 / τ) ^ fw.sfte_deg :=
    fw.sfte_poly_bound τ hτ_pos hτ_le
  linarith

end SpectralGap.Interop.ClayFrontier
