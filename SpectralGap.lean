/-
  SpectralGap — Machine-verified spectral mass gap for Yang-Mills theory

  A Lean4 formalization of Theorems 1, 2, 3, and 4 from
  "Spectral Mass Gap in Self-Consistent Soliton Backgrounds:
   Emergence, Classification and Spectral Truncation"
  (F. Déchery, 2026)

  THEOREM MAP
  ───────────
  Theorem 1 (§2): Spectral gap — unconditional
    0 < ε_val < M_q for any hedgehog soliton with B = 1

  Theorem 2 (§7): Mass gap — conditional on existence
    If non-trivial YM QFT exists (Wightman), then Δ > 0

  Theorem 3 (§7.7): Existence and mass gap
    For any compact simple G, a non-trivial YM QFT exists (OS axioms)
    with mass gap Δ > 0

  Theorem 4 (§8): Classification criterion
    A field theory has a spectral mass gap iff
    (i) NL self-trapping + (ii) π_k(M) ≠ 0

  PROOF ARCHITECTURE
  ──────────────────
  Theorem 1 ← Wronskian + Weyl-Titchmarsh + Kato perturbation
  Theorem 2 ← β₀ > 0 + trace anomaly + glueball exclusion
  Theorem 3 ← Wilson lattice + Seiler + Bałaban + Theorem 2
  Theorem 4 ← Theorem 1 (sufficiency) + Bott periodicity

  Author: F. Déchery
  Date: October 2026
-/

-- Foundations
import SpectralGap.Foundations.TopologicalPreliminaries
import SpectralGap.Foundations.SpectralTheory
import SpectralGap.Foundations.PhysicalAxioms
import SpectralGap.Foundations.StepWitness

-- Theorem 1: Spectral gap
import SpectralGap.Theorem1.DiracOperator
import SpectralGap.Theorem1.StepProfile
import SpectralGap.Theorem1.WronskianAnalysis
import SpectralGap.Theorem1.SpectralFlow
import SpectralGap.Theorem1.SmoothProfile
import SpectralGap.Theorem1.MassGap

-- Theorem 2: Conditional mass gap
import SpectralGap.Theorem2.TraceAnomaly
import SpectralGap.Theorem2.GlueballExclusion
import SpectralGap.Theorem2.WeinbergWitten
import SpectralGap.Theorem2.HooftAnomaly
import SpectralGap.Theorem2.WeinbergVectorExclusion
import SpectralGap.Theorem2.HaagRuelleDecomposition
import SpectralGap.Theorem2.WeinbergWittenBridge
import SpectralGap.Theorem2.FieldGoldstone
import SpectralGap.Theorem2.GoldstoneTraceAnomaly
import SpectralGap.Theorem2.ProvedBridges
import SpectralGap.Theorem2.FullChannelExclusion
import SpectralGap.Theorem2.ConditionalMassGap

-- Theorem 3: Existence and mass gap
import SpectralGap.Theorem3.LatticeConstruction
import SpectralGap.Theorem3.ExistenceAndGap
import SpectralGap.Theorem3.HeatKernelGap
import SpectralGap.Theorem3.OntologicalClosure

-- Theorem 4: Classification
import SpectralGap.Theorem4.Classification

-- Grand Assembly & Spectral Truncation
import SpectralGap.MasterTheorem
import SpectralGap.SpectralTruncation

-- Interop
import SpectralGap.Interop.OpenAI_Bridge
import SpectralGap.Interop.ProvedAssembly
import SpectralGap.Interop.ClayFrontier

-- Probe Axioms Programme
import SpectralGap.ProbeAxioms.Foundations.PhysicalFieldFramework
import SpectralGap.ProbeAxioms.Foundations.FieldExcitation
import SpectralGap.ProbeAxioms.Foundations.ProbeConstraints
import SpectralGap.ProbeAxioms.Foundations.RAGEVacuum
import SpectralGap.ProbeAxioms.Foundations.YMGaugeConnection
import SpectralGap.ProbeAxioms.Prop1.Ignatowski
import SpectralGap.ProbeAxioms.Prop1.IgnatowskiProof
import SpectralGap.ProbeAxioms.Prop1.Malament
import SpectralGap.ProbeAxioms.Prop1.LorentzDerivation
import SpectralGap.ProbeAxioms.Prop2.SpectralTruncation
import SpectralGap.ProbeAxioms.Prop3.SpectralTypes
import SpectralGap.ProbeAxioms.Prop3.ForwardCone
import SpectralGap.ProbeAxioms.Prop3.StabilityLemma
import SpectralGap.ProbeAxioms.Prop3.TachyonExclusion
import SpectralGap.ProbeAxioms.Prop3.Prop3Assembly
import SpectralGap.ProbeAxioms.Prop7.WightmanAssembly
import SpectralGap.ProbeAxioms.Prop8.MassGapFromField
import SpectralGap.ProbeAxioms.ProbeAxioms
import SpectralGap.ProbeAxioms.ProbeExclusionBridge
