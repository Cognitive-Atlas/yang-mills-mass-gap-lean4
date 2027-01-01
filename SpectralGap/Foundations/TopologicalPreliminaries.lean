/-
  **TopologicalPreliminaries.lean**

  Foundations for the topological ingredients of the spectral mass gap theorem.

  Mathematical content (Main text, §6.1 — Proposition 3):
  ─────────────────────────────────────────────────────────
  For any compact simple Lie group G, π₃(G) = ℤ (Bott periodicity).
  This universality result guarantees that:
    (i)   Topologically non-trivial solitons exist in any G-valued chiral model.
    (ii)  The Dirac operator admits a spectral flow indexed by the winding number B.
    (iii) The mass gap mechanism of Theorem 1 applies to all compact simple G.

  After cleanup: only WindingNumber (used by DiracOperator.lean) is retained.
  Documentation-only theorems proving True have been removed.

  Reference: Bott, R. (1959). "The stable homotopy of the classical groups."
  Annals of Mathematics, 70(2), 313–337.
-/

import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.GroupTheory.FreeAbelianGroup

set_option autoImplicit false

namespace SpectralGap

/-! ## Winding numbers and topological degree -/

/-- A winding number is an integer labeling the homotopy class of a map S³ → G.
    In physics, this is the baryon number B. -/
structure WindingNumber where
  val : ℤ
  deriving Repr, DecidableEq

instance : Zero WindingNumber := ⟨⟨0⟩⟩
instance : One WindingNumber := ⟨⟨1⟩⟩
instance : Add WindingNumber := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg WindingNumber := ⟨fun a => ⟨-a.val⟩⟩

end SpectralGap
