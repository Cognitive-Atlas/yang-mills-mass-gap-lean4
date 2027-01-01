# `yang-mills-mass-gap-lean4` — Conditional Yang–Mills Mass-Gap Formalization (`E2-VI-A`, Release `v1.0`)

Machine-checked Lean 4 (`leanprover/lean4:v4.36.0-rc2`, Mathlib) formalization accompanying:

> **Fabien Déchery**, *Spectral Mass Gap in Self-Consistent Soliton Backgrounds: Emergence, Classification and Spectral Truncation* (`E2-VI-A`, [HAL: hal-05793310](https://hal.science/hal-05793310), PDF & SM II mirrored in [`Cognitive-Atlas/tetralogy-papers`](https://github.com/Cognitive-Atlas/tetralogy-papers)).

**License:** `MIT` (code) · Accompanying manuscript & Supplementary Materials: `CC BY-NC-ND 4.0` (HAL).

---

## Scope & Epistemic Boundary (Read First)

**This repository does NOT claim an unconditional proof of the Clay Millennium Yang–Mills Mass Gap Problem.**

What is formally machine-checked here (`61` active `.lean` modules, `11,689` non-blank lines, `232` declarations [`209` public theorems + `19` private theorems + `4` lemmas], `142` executable `#print axioms` checks, **`0 sorry`**, **`0 native_decide`**):

1. **Unconditional Soliton Valence Gap (Theorem 1 & Proposition 1bis):** Inside the binding window $R_{\min} < R < R_c$, any monotone $B = 1$ hedgehog background satisfies $0 < \varepsilon_{\mathrm{val}} < M_q$ via Abel non-normalizability, Kato spectral flow, and Riccati–Prüfer bounds (`SmoothProfile.lean` explicitly isolates `dirac_nodeless` as a conditional analytic input).
2. **Conditional 4D Wightman Yang–Mills Mass Gap (Theorem 2):** Proves $\Delta > 0$ *conditionally* for any non-trivial 4D Wightman Yang–Mills theory satisfying three explicitly isolated infrared hypotheses—asymptotic completeness / no gapless conformal continuum ($H_{\mathrm{cont}}$), vector-singlet neutrality ($H_{\mathrm{vec}}$), and unbroken $\theta = 0$ parity / no massless $0^{-+}$ pseudoscalar ($H_{\mathrm{ps}}$)—via the trace anomaly and channel exclusion. `ClayFrontier.lean` certifies the exact propositional dependency decomposition (external QFT proofs of Weinberg–Witten, Vafa–Witten, and Haag–Ruelle remain external inputs).
3. **Two-Route Structural Synthesis (Theorems 3-A / 3-B) & Taxonomy (Proposition 4):** Separates the nonlinear Emergence Route from constructive lattice QFT barriers (Condition C.2) and formalizes an 8/8 model taxonomy.
4. **OpenAI Interoperability Bridge (`SpectralGap/Interop/`):** Formal interface connecting the conditional channel-exclusion theorem to the external Lean 4 periodic-lattice existence theorem (`OpenAI-YM-20261028`).

---

## Complete Inventory of All `11` Isolated Custom Axioms

Every custom axiom in this repository is explicitly isolated below (zero hidden axioms, zero `sorry`, zero `native_decide`):

| # | File (line) | Axiom Declaration | Role / External Dependency |
|---:|:---|:---|:---|
| 1 | `SpectralGap/Foundations/PhysicalAxioms.lean:318` | `IsPureYMQFT : YMTheoryData -> Prop` | Abstract predicate designating pure 4D Wightman Yang–Mills theories |
| 2 | `SpectralGap/MasterTheorem.lean:225` | `lattice_existence` | Classical constructive existence interface (Wilson/Seiler/Bałaban) |
| 3 | `SpectralGap/MasterTheorem.lean:231` | `physics_channel_exclusion` | External QFT channel-exclusion input bundle (`H_cont, H_vec, H_ps`) |
| 4 | `SpectralGap/Interop/OpenAI_Bridge.lean:193` | `openai_existence` | Formal citation of `YangMills.jointExistence` (`OpenAI-YM-20261028`) |
| 5 | `SpectralGap/Interop/OpenAI_Bridge.lean:200` | `physics_channel_exclusion_ww` | Refined channel-exclusion bundle with Weinberg–Witten factored out |
| 6 | `SpectralGap/Interop/OpenAI_Bridge.lean:295` | `physics_fully_derived` | Downstream bridge interface for derived channel-exclusion hypotheses |
| 7 | `SpectralGap/Interop/ProvedAssembly.lean:48` | `openai_existence_v2` | Typed `ProvedAssembly` citation of external continuum existence |
| 8 | `SpectralGap/Interop/ProvedAssembly.lean:52` | `proved_physics_instance` | Typed `ProvedAssembly` channel-exclusion instance |
| 9 | `SpectralGap/ProbeAxioms/Foundations/PhysicalFieldFramework.lean:269` | `physical_field_exists` | Probe-axiomatic substrate framework interface (links to `E1-III`) |
| 10 | `SpectralGap/ProbeAxioms/Foundations/RAGEVacuum.lean:294` | `nl_field_exists` | Nonlinear localized-field core interface (links to `E1-II` / `E2-0`) |
| 11 | `SpectralGap/ProbeAxioms/Foundations/YMGaugeConnection.lean:287` | `ym_gauge_connection_exists` | Yang–Mills gauge-connection realization interface |

*(The remaining 20 core articles of the Foundation & Emergence programmes compile with **zero Mathlib** and **zero custom axioms** in [**`Cognitive-Atlas/tetralogy-lean4`**](https://github.com/Cognitive-Atlas/tetralogy-lean4).)*

---

## Quick Verification

```bash
# Requires elan / Lean v4.36.0-rc2
lake exe cache get
lake build
```

Forthcoming releases (`v2.0`) will add companion repositories / modules for constructive Euclidean ultraviolet reduction and the 4D spinning conformal bootstrap upon archival deposit.
