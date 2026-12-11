# erdos538-lean

Kernel-checked Lean 4 (`v4.33.1`, Mathlib `v4.33.1`, standard axioms only) formalization of **Theorem 1** (Eqs. 1–2), **Lemma 3** (Eq. 5), the **harmonic factorization transfer and central-window Poisson comparison** (Sections 4–6, Eqs. 6–10), and the **exact first-loss characterization** (Section 9, Eq. 12) for **Erdős Problem #538** ([erdosproblems.com/538](https://www.erdosproblems.com/538), `JSP-000431`), targeting [`FormalConjectures/ErdosProblems/538.lean`](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/538.lean) (commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`).

Zero external Lake dependencies beyond Mathlib `v4.33.1` (includes self-contained Mathlib-only proofs of Mertens-type first and second `O(1)`-error bounds in `Erdos538/Mertens.lean`). Every audited declaration across all 8 declaration-bearing modules depends strictly on `[propext, Classical.choice, Quot.sound]` (enforced fail-closed via `#guard_msgs` in `AxiomAudit.lean`), with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide` / `bv_decide`, and passes independent `lake env leanchecker` replay.

## Mathematical Attribution & Role Separation

- **Mathematical solution:** **Adam Henriksson**, *"Reciprocal mass with bounded prime multiplicities"* (revised preprint v1.1, December 8, 2026: [pinned GitHub commit `47a81628`](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-538/Erdos-538-reciprocal-mass.pdf); public v1 record [Zenodo `24963655`](https://zenodo.org/records/24963655); submitted in [`TheJustinSunPrize/awards#5729`](https://github.com/TheJustinSunPrize/awards/pull/5729), independent mathematical review pending). Equation numbers below refer to v1.1.
- **Prior related work:** Paul Erdős (problem statement, no later than 1973); C. Snyder (July 2026 order-of-magnitude announcement); William J. Blair (Lean 4 formalization of `erdos_538.matching_order`); J. Yang & X. Zhu (2026); O. Pikhurko, J. Yang & X. Zhu (2026).
- **Lean 4 formalization:** **Christopher Hamilton** ([@hamiltoneyeinc](https://github.com/hamiltoneyeinc), ORCID [0009-0007-5367-8615](https://orcid.org/0009-0007-5367-8615)), authored and verified with AI assistance (Google Gemini, Anthropic Claude, OpenAI Codex). See [`AUTHORS.md`](AUTHORS.md).
- **Role separation:** This repository claims **Lean 4 formalization credit only**, separate from mathematical-solver credit.

## Primary Formal Target

`Erdos538/Defs.lean` copies `representations`, `Admissible`, `reciprocalMass`, and `maxMass` verbatim from `FormalConjectures/ErdosProblems/538.lean` (commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`, Apache-2.0) and instantiates the upstream `erdos_538.answer` placeholder with Henriksson's prime-free finite-combinatorial entire function `entireF r (Real.log (Real.log (N : ℝ)))` (Eq. 1):

```lean
theorem erdos_538 : ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] erdos_538.answer r
```

An external statement lock outside `namespace Erdos538` in [`AxiomAudit.lean`](AxiomAudit.lean) verifies the exact fully qualified signature against `Asymptotics.IsEquivalent Filter.atTop`. Neither `cCoeff` nor `entireF` nor `erdos_538.answer` references `maxMass`, `Admissible`, `representations`, `Nat.Prime`, or `turanLim`: for `j ≥ 2`, `cCoeff r j` is defined purely finitely on `Fin (j ^ 3)` and proved equal to `(polyI r j).natDegree / Nat.choose (j ^ 3) j` in `Erdos538.cCoeff_eq_normalized_deg_polyI`.

## Module Map & Formalized Results

| Module | Lines | Main Exported Theorems | Preprint Reference (v1.1) |
| --- | ---: | --- | --- |
| [`Erdos538/Defs.lean`](Erdos538/Defs.lean) | 86 | `representations`, `Admissible`, `reciprocalMass`, `maxMass`, `IsSimplexAdmissible`, `turanDensityFinite`, `cCoeff`, `entireF`, `erdos_538.answer` | Upstream `538.lean` + §1, Eq. (1) |
| [`Erdos538/Mertens.lean`](Erdos538/Mertens.lean) | 519 | `harmonicReal_sub_log_bounded`, `harmonicReal_mul_exp_neg_log_log_tendsto`, `mertens_first_bounded`, `mertens_second_bounded`, `middleMass_sub_log_log_le`, `middlePrimes_sum_log_div_sub_one`, `middlePrimes_sum_inv_sq` | §4 (self-contained Mertens-type bounds & middle-prime window) |
| [`Erdos538/SimplexTuran.lean`](Erdos538/SimplexTuran.lean) | 718 | `turanLim_antitone`, `turanLim_le_div`, `one_div_two_mul_sq_le_turanLim`, `weighted_simplex_sum_le_turanLim`, `cCoeff_mul_le_turanLim`, `turanLim_le_cCoeff`, `cCoeff_eq_normalized_deg_polyI` | §1 Eq. (1) polynomial bridge & §3 Lemma 3, Eq. (5) |
| [`Erdos538/HarmonicTransfer.lean`](Erdos538/HarmonicTransfer.lean) | 1,584 | `maxMass_div_harmonic_le`, `harmonic_turanLim_le_maxMass`, `smoothedTuranShift_le_maxMass_div_harmonic` | §§4–5, Lemma 4 & Eqs. (6)–(8) (pure `Finset` factorization + atom encoding) |
| [`Erdos538/CentralWindow.lean`](Erdos538/CentralWindow.lean) | 591 | `poisson_upper_tail`, `poisson_lower_tail`, `smoothedTuran_lower_bound`, `smoothedTuranShift_approx`, `entireF_pos`, `exp_neg_mul_entireF_approx` | §6, Eqs. (9)–(10) |
| [`Erdos538/FirstLoss.lean`](Erdos538/FirstLoss.lean) | 177 | `maxMass_eq_harmonic_of_lt_firstLossThreshold`, `maxMass_firstLossThreshold`, `firstLossThreshold_two` (`15`), `firstLossThreshold_three` (`105`), `firstLossThreshold_four` (`1155`), `maxMass_two_fifteen` (`H_14`) | §9, Eq. (12) |
| [`Erdos538/Theorem1.lean`](Erdos538/Theorem1.lean) | 145 | `erdos_538_quantitative`, `erdos_538` | §1 Theorem 1, Eq. (2) & upstream `538.lean` |
| [`Erdos538/Main.lean`](Erdos538/Main.lean) | 30 | `main_package` (unified conjunction of all main results) | Bundle |
| [`Erdos538.lean`](Erdos538.lean) | 8 | Root barrel importing all 8 modules | Root |
| [`AxiomAudit.lean`](AxiomAudit.lean) | 74 | External fully qualified statement lock + `#guard_msgs` fail-closed `#print axioms` on 34 declarations | Audit |

## Explicit Scope Boundary

- **Formalized (unconditional, kernel-checked Lean 4, standard axioms only):** Theorem 1 (Eq. 2, uniform in `r ≥ 2`, plus verbatim upstream `Erdos538.erdos_538` with the answer placeholder instantiated as `F_r(log log N)`), the Eq. (1) inclusion–exclusion polynomial normalized-degree formula (`cCoeff_eq_normalized_deg_polyI`), Lemma 3 (Eq. 5 and the arbitrary-distribution labeling transfer), Sections 4–6 (harmonic factorization, upper bound Eq. 6, atom-encoding permutation lower bound Eq. 7, divisor-sum moment shift Eq. 8, central-window Poisson comparison Eqs. 9–10), Section 9 (first loss occurs at `T_r`: `M_r(N) = H_N` for `N < T_r`, `M_r(T_r) = H_{T_r - 1}`, and witnesses for `r = 2, 3, 4`), and self-contained Mertens-type `O(1)`-error estimates.
- **Not formalized here:** Theorem 2's arbitrary prime-subset extension (`M_{r,P}(N)`), Section 7 (growing multiplicity `r / log λ → ∞` and fixed-`r` Pikhurko–Yang–Zhu Turán constant bounds), and Section 8 (Corollary 5, GRH-conditional prime classes). As stated in Henriksson §1, Theorem 1 gives an exact prime-free asymptotic equivalent `F_r(log log N)` and does not determine an elementary leading constant for fixed `r`.

## Independent Verification & Reproduction

Pinned toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (see [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)).

```bash
git clone https://github.com/hamiltoneyeinc/erdos538-lean.git
cd erdos538-lean
git checkout v1.0.0
sha256sum -c --strict MANIFEST.sha256
lake exe cache get
lake build Erdos538
lake env lean -DwarningAsError=true AxiomAudit.lean
for m in Defs Mertens SimplexTuran HarmonicTransfer CentralWindow FirstLoss Theorem1 Main; do
  lake env leanchecker "Erdos538.$m" || exit 1
done
lake env leanchecker Erdos538
```

See [`VERIFICATION.txt`](VERIFICATION.txt) for the recorded build, hygiene, axiom-audit, and `leanchecker` replay log, and [`MANIFEST.sha256`](MANIFEST.sha256) for file digests.

## Licenses

- Original Lean 4 formalization code and documentation: **MIT License** ([`LICENSE`](LICENSE)).
- Upstream definitions (`Erdos538/Defs.lean`) and theorem statement (`Erdos538/Theorem1.lean`) copied from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/538.lean` @ `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`): **Apache License 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE)).
