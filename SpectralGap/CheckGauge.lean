/-
  SpectralGap/CheckGauge.lean

  AXIOM AUDIT — YM GAUGE CONNECTION CHAIN
  ════════════════════════════════════════════

  Verifies the axiom chain from ym_gauge_connection_exists
  down to PhysicalFieldFramework and mass gap.

  Expected output after build:

  ```
  -- Pure constructions (0 custom axioms):
  'nl_field_from_gauge_connection' depends on axioms: [propext]
  'physical_field_from_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]

  -- From the gauge connection axiom:
  'nl_field_from_gauge_axiom' depends on axioms: [propext, ym_gauge_connection_exists]
  'physical_field_from_gauge_axiom' depends on axioms: [propext, Classical.choice, Quot.sound, ym_gauge_connection_exists]

  -- Comparison with previous axioms:
  'physical_field_exists' depends on axioms: [physical_field_exists]
  'nl_field_exists' depends on axioms: [nl_field_exists]
  'ym_gauge_connection_exists' depends on axioms: [ym_gauge_connection_exists]
  ```

  Author: F. Déchery
  Date: November 2026

-/

import SpectralGap.ProbeAxioms.Foundations.YMGaugeConnection

-- Pure constructions (should have 0 custom axioms):
#print axioms SpectralGap.ProbeAxioms.Foundations.nl_field_from_gauge_connection
#print axioms SpectralGap.ProbeAxioms.Foundations.physical_field_from_gauge

-- From the gauge connection axiom (should have exactly 1: ym_gauge_connection_exists):
#print axioms SpectralGap.ProbeAxioms.Foundations.nl_field_from_gauge_axiom
#print axioms SpectralGap.ProbeAxioms.Foundations.physical_field_from_gauge_axiom

-- Comparison: previous axioms
#print axioms SpectralGap.ProbeAxioms.Foundations.physical_field_exists
#print axioms SpectralGap.ProbeAxioms.Foundations.nl_field_exists
#print axioms SpectralGap.ProbeAxioms.Foundations.ym_gauge_connection_exists

-- Consistency witnesses (0 custom axioms):
#print axioms SpectralGap.ProbeAxioms.Foundations.consistency_pff
#print axioms SpectralGap.ProbeAxioms.Foundations.consistency_nlcore
#print axioms SpectralGap.ProbeAxioms.Foundations.consistency_ymconn
