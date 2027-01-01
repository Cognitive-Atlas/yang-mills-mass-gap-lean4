/-
  **SpectralTheory.lean**

  Foundations for spectral theory of self-adjoint operators on Hilbert spaces.

  Mathematical content (Main text, §2.3):
  ─────────────────────────────────────────
  The proof of Theorem 1 uses three pieces of spectral-theoretic machinery:

  1. **Wronskian analysis** (step i): The Wronskian W(r) of two independent
     solutions of the radial Dirac equation. W(0) = -1 ≠ 0 confirms linear
     independence. Combined with oscillatory asymptotics, this shows ε = 0
     is not in the point spectrum.

  2. **Weyl–Titchmarsh theory** (step i): Classification of singular endpoints
     as limit-point or limit-circle. For the Dirac operator at ε = 0, the
     operator is in the limit-point regime at infinity: neither independent
     solution is L²(ℝ³), so there is no normalizable zero mode.

  3. **Kato perturbation theory** (step ii): Continuous dependence of isolated
     eigenvalues on the parameter t in the family F_t = tF. This ensures the
     spectral flow is continuous. Encoded in SpectralFlowData.ε_continuous.

  References:
    • Weyl, H. (1910). Math. Ann. 68, 220–269.
    • Titchmarsh, E.C. (1962). Eigenfunction Expansions, Part I.
    • Kato, T. (1966). Perturbation Theory for Linear Operators.
    • Reed, M. & Simon, B. (1978). Methods of Modern Mathematical Physics, Vol. IV.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace SpectralGap

/-! ## Wronskian theory

  The Wronskian W(r) = f(r)g'(r) - f'(r)g(r) of two solutions f, g of a
  second-order ODE. If W ≠ 0, the solutions are linearly independent.
-/

/-- The Wronskian of two functions at a point.
    Paper: "The Wronskian of the two independent solutions satisfies W(0) = -1 ≠ 0" -/
noncomputable def wronskian (f g f' g' : ℝ → ℝ) (r : ℝ) : ℝ :=
  f r * g' r - f' r * g r

/- Wronskian linear independence criterion (standard ODE theorem, unused in core chain) -/

/-! ## Weyl–Titchmarsh classification

  For a singular Sturm-Liouville problem on [a, ∞), the endpoint ∞ is
  classified as:
    • **Limit-circle (LC)**: ALL solutions are L² near infinity.
    • **Limit-point (LP)**: at most ONE solution is L² near infinity.

  In the limit-point case, if both independent solutions oscillate
  (as happens for ε = 0 in our problem), NEITHER is L², so there is
  no normalizable eigenfunction.
-/

/-- Classification of a singular endpoint. -/
inductive WeylTitchmarshClass where
  | limitPoint : WeylTitchmarshClass
  | limitCircle : WeylTitchmarshClass
  deriving Repr, DecidableEq

end SpectralGap
