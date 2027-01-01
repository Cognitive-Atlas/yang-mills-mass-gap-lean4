/-
  SpectralGap/ProbeAxioms/ProbeAxioms.lean

  ENTRY POINT: companion axiomatic paper — Probe Axioms

  Machine-verified formalization of the proof chain from
  Foundation Paper III (F. Déchery, 2026):

  PROPOSITION MAP
  ───────────────
  Prop 0:  Triad → A1, A2, A3 (conceptual bridge)
  Prop 0b: Spectral Truncation hierarchy (conceptual)
  Prop 1:  A2 → Lorentz invariance + microcausality (W1, W4)
  Prop 3:  A1+A2 → spectral condition + CPT (W2, W5)

  DERIVED WIGHTMAN AXIOMS
  ───────────────────────
  W1 (Poincaré covariance)  ← Prop 1 (Ignatowski)
  W2 (Spectral condition)   ← Prop 3 (stability lemma)
  W4 (Locality)             ← Prop 1 (Malament)
  W5 (CPT)                  ← Prop 3 (Jost 1957)

  PROOF ARCHITECTURE
  ──────────────────
  Prop 1: A2 → Ignatowski → Lorentz → Malament → microcausality
  Prop 3: A1+A2 → forward cone → stability → W2 → Jost → CPT

  This module connects UPSTREAM to the Objectivity Triad (Foundation Paper I)
  and DOWNSTREAM to the SpectralGap module (Emergence Paper VI Theorems 1-4)
  via the Wightman axioms W1-W6.

  Lean 4.36.0-rc2 + Mathlib
  Author: F. Déchery
  Date: November 2026

-/

-- Foundations: Probe axioms A1, A2, A3
import SpectralGap.ProbeAxioms.Foundations.ProbeConstraints

-- Proposition 1: A2 → Lorentz + microcausality
import SpectralGap.ProbeAxioms.Prop1.Ignatowski
import SpectralGap.ProbeAxioms.Prop1.Malament
import SpectralGap.ProbeAxioms.Prop1.LorentzDerivation

-- Proposition 3: A1+A2 → spectral condition + CPT
import SpectralGap.ProbeAxioms.Prop3.ForwardCone
import SpectralGap.ProbeAxioms.Prop3.StabilityLemma
import SpectralGap.ProbeAxioms.Prop3.Prop3Assembly

-- Bridge: Probe Axioms → Channel Exclusion (Route A∩B)
import SpectralGap.ProbeAxioms.ProbeExclusionBridge
