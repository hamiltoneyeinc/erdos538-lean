import Erdos538.Defs
import Erdos538.Mertens
import Erdos538.SimplexTuran
import Erdos538.HarmonicTransfer
import Erdos538.CentralWindow
import Erdos538.FirstLoss
import Erdos538.Theorem1

open Asymptotics Filter

namespace Erdos538

theorem main_package :
    (∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] erdos_538.answer r) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - erdos_538.answer r N| ≤
        C * deltaErr (Real.log (Real.log (N : ℝ))) * erdos_538.answer r N) ∧
    (∀ r j : ℕ, 2 ≤ j → (cCoeff r j : ℝ) =
      ((polyI r j).natDegree : ℝ) / (Nat.choose (j ^ 3) j : ℝ)) ∧
    (∀ r : ℕ, 2 ≤ r → Antitone (turanLim r)) ∧
    (∀ r j : ℕ, 2 ≤ r → 1 ≤ j → 1 / (2 * (j : ℝ) ^ 2) ≤ turanLim r j) ∧
    (∀ r j : ℕ, 1 ≤ j → turanLim r j ≤ (r : ℝ) / ((j : ℝ) + 1)) ∧
    (∀ r N : ℕ, 2 ≤ r → N < firstLossThreshold r → maxMass r N = harmonicReal N) ∧
    (∀ r : ℕ, 2 ≤ r → maxMass r (firstLossThreshold r) = harmonicReal (firstLossThreshold r - 1)) :=
  ⟨erdos_538, erdos_538_quantitative, fun _ _ => cCoeff_eq_normalized_deg_polyI,
    fun _ hr _ _ hj => turanLim_antitone hr hj,
    fun _ _ => one_div_two_mul_sq_le_turanLim, fun _ _ => turanLim_le_div,
    fun _ _ => maxMass_eq_harmonic_of_lt_firstLossThreshold, fun _ => maxMass_firstLossThreshold⟩

end Erdos538
