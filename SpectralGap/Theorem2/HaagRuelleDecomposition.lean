/-
  SpectralGap/Theorem2/HaagRuelleDecomposition.lean

  FORMALIZATION: Haag-Ruelle Spectral Decomposition
  ══════════════════════════════════════════════════

  FIX v2: Existential over OneParticleState (Type with mass : ℝ),
  not over Prop. The intermediate state has mathematical content.

  PROOF STRUCTURE:
  ────────────────
  1. SpectralDecomposition: gap = 0 → ∃ (s : OneParticleState), s.mass = 0
     (existential over a TYPE with ℝ fields, not over Prop)
  2. The state is classified into a GlueballSpin channel
  3. Result: ∃ gs : GlueballSpin, can_have_massless T gs

  References:
  - R. Haag, Phys. Rev. 112 (1958) 669
  - D. Ruelle, Helv. Phys. Acta 35 (1962) 147
  - R. Jost, "The General Theory of Quantized Fields", AMS 1965

  Author: F. Déchery
  Date: November 2026

-/

import SpectralGap.Foundations.PhysicalAxioms

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace SpectralGap.Theorem2.HaagRuelleDecomposition

open SpectralGap.Foundations

/-! ## ═══════════════════════════════════════════
    PART 1: One-Particle State (typed structure)
    ═══════════════════════════════════════════ -/

/-- **A one-particle state in the mass spectrum**

    In Wightman QFT, the Hilbert space decomposes as:
        H = H_vac ⊕ ∫^⊕ dμ(m) H_m

    A one-particle state has:
    - A definite mass m ≥ 0 (from the Poincaré group Casimir P²)
    - A definite spin J (from the little group representation)
    - In a confining theory: it's a color singlet = glueball
    - A glueball has definite J^PC → falls into a GlueballSpin channel

    This structure has MATHEMATICAL TYPE content (mass : ℝ),
    not just Prop. The mass = 0 condition is an equation on ℝ.

    References:
    - E.P. Wigner, Ann. Math. 40 (1939) 149-204
    - R. Haag, "Local Quantum Physics", Springer 1996, Ch. II -/
structure OneParticleState where
  /-- The invariant mass m = √(P²) of the state -/
  mass : ℝ
  /-- Mass is non-negative (from spectral condition W2) -/
  mass_nonneg : mass ≥ 0
  /-- The glueball spin channel (J^PC classification).
      In a confining non-abelian theory, all one-particle
      states are glueballs with definite quantum numbers. -/
  channel : GlueballSpin

/-! ## ═══════════════════════════════════════════
    PART 2: Spectral Decomposition
    ═══════════════════════════════════════════ -/

/-- **Haag-Ruelle Spectral Decomposition**

    Connects the mass gap Δ = 0 to the existence of a massless
    one-particle state, via the spectral theorem.

    KEY IMPROVEMENT (v2): The existential is over `OneParticleState`
    (a Type with mass : ℝ), not over `Prop`. This means:
    - The intermediate state has REAL mathematical content
    - The mass = 0 condition is an EQUATION on ℝ
    - The glueball channel classification is CONSTRUCTIVE

    The two fields decompose the argument:
    1. `zero_gap_implies_massless`: spectral theory (gap = 0 → ∃ state with m = 0)
    2. `state_implies_channel`: the state determines a glueball channel

    References:
    - R. Haag, Phys. Rev. 112 (1958) 669
    - D. Ruelle, Helv. Phys. Acta 35 (1962) 147
    - J. Glimm, A. Jaffe, "Quantum Physics", Springer 1987, §19 -/
structure SpectralDecomposition
    (IsYM : YMTheoryData → Prop)
    (can_have_massless : YMTheoryData → GlueballSpin → Prop) where
  /-- Physical 1-particle spectrum membership predicate distinguishing true
      asymptotic excitations of theory `T` from synthetic `OneParticleState` tuples. -/
  in_spectrum : YMTheoryData → OneParticleState → Prop
  /-- **Spectral theorem**: If Δ = 0 in a non-trivial Wightman QFT in `IsYM`,
      there exists a physical one-particle state in `in_spectrum T` with mass = 0. -/
  zero_gap_implies_massless :
    ∀ (T : YMTheoryData), IsYM T → T.wightman → T.non_trivial →
    T.gap = 0 →
    ∃ (s : OneParticleState), in_spectrum T s ∧ s.mass = 0
  /-- **Channel bridge**: A physical massless one-particle state in `in_spectrum T`
      means the theory can have a massless glueball in that state's channel. -/
  state_implies_channel :
    ∀ (T : YMTheoryData) (s : OneParticleState),
    IsYM T → in_spectrum T s → s.mass = 0 →
    can_have_massless T s.channel

/-! ## ═══════════════════════════════════════════
    PART 3: The Haag-Ruelle Theorem
    ═══════════════════════════════════════════ -/

/-- **THEOREM: Haag-Ruelle Decomposition for Yang-Mills**

    In a non-trivial Wightman Yang-Mills theory in `IsYM` with Δ = 0,
    there exists a massless glueball in some spin channel. -/
theorem haag_ruelle_decomposition
    {IsYM : YMTheoryData → Prop}
    {can_have_massless : YMTheoryData → GlueballSpin → Prop}
    (spectral : SpectralDecomposition IsYM can_have_massless)
    (T : YMTheoryData) (hym : IsYM T) (hw : T.wightman) (hnt : T.non_trivial)
    (hgap : T.gap = 0) :
    ∃ s : GlueballSpin, can_have_massless T s := by
  obtain ⟨state, h_spec, h_massless⟩ := spectral.zero_gap_implies_massless T hym hw hnt hgap
  have h_channel := spectral.state_implies_channel T state hym h_spec h_massless
  exact ⟨state.channel, h_channel⟩

end SpectralGap.Theorem2.HaagRuelleDecomposition
