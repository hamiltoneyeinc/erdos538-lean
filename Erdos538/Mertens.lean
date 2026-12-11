import Mathlib
import Erdos538.Defs

/-! The Mertens estimates adapt Erdos856/Mertens.lean (MIT, Christopher Hamilton). -/

namespace Erdos538

open Finset Filter Real
open scoped ArithmeticFunction
noncomputable section

def harmonicReal (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ)

private theorem harmonicReal_eq (N : ℕ) : harmonicReal N = (harmonic N : ℝ) := by
  simp only [harmonicReal, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem harmonicReal_sub_log_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → |harmonicReal N - log (N : ℝ)| ≤ C := by
  refine ⟨1, one_pos, fun N hN => ?_⟩
  rw [harmonicReal_eq, abs_le]
  have h := (log_le_log (x := (N : ℝ)) (y := ((N + 1 : ℕ) : ℝ))
    (by exact_mod_cast hN) (by exact_mod_cast Nat.le_succ N)).trans (log_add_one_le_harmonic N)
  exact ⟨by linarith, by linarith [harmonic_le_one_add_log N]⟩

private theorem log_nat_tendsto : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem harmonicReal_mul_exp_neg_log_log_tendsto :
    Tendsto (fun N : ℕ => harmonicReal N * exp (-log (log (N : ℝ)))) atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_harmonic_sub_log.mul (tendsto_inv_atTop_zero.comp log_nat_tendsto))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  change 1 + ((harmonic N : ℝ) - log (N : ℝ)) * (log (N : ℝ))⁻¹ = _
  rw [harmonicReal_eq, exp_neg, exp_log hlog, sub_mul, mul_inv_cancel₀ hlog.ne']
  ring

private theorem sum_filtered_Icc_split (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    (∑ n ∈ (Icc 1 N).filter P, f n) - (∑ n ∈ (Icc 1 K).filter P, f n) =
      ∑ n ∈ (Icc (K + 1) N).filter P, f n := by
  have hs : (Icc 1 K).filter P ⊆ (Icc 1 N).filter P :=
    filter_subset_filter _ (Icc_subset_Icc_right hKN)
  have he : (Icc 1 N).filter P \ (Icc 1 K).filter P = (Icc (K + 1) N).filter P := by
    ext n
    simp only [Finset.mem_sdiff, mem_filter, mem_Icc]
    by_cases hp : P n
    · simp [hp]
      omega
    · simp [hp]
  rw [← he, sub_eq_iff_eq_add]
  exact (sum_sdiff hs).symm

theorem harmonicReal_sub_le_log (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    harmonicReal M - harmonicReal N ≤ log ((M : ℝ) / (N : ℝ)) := by
  have hs := sum_filtered_Icc_split (fun n => (1 : ℝ) / (n : ℝ)) (fun _ => True) hN hNM
  simp only [filter_true] at hs
  simp only [harmonicReal]
  rw [hs, show Icc (N + 1) M = Ioc N M from Icc_succ_left_eq_Ioc N M,
    ← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add',
    log_div (by exact_mod_cast (show M ≠ 0 by omega)) (by exact_mod_cast (show N ≠ 0 by omega))]
  calc
    _ ≤ ∑ n ∈ Ico N M, (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast (hN.trans (mem_Ico.1 hn).1)
      have hn₁ : 0 < (n : ℝ) + 1 := by positivity
      have h := one_sub_inv_le_log_of_pos (div_pos hn₁ hn₀)
      rw [log_div hn₁.ne' hn₀.ne', inv_div] at h
      have he : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      simpa only [he, Nat.cast_add, Nat.cast_one] using h
    _ = _ := sum_Ico_sub (fun n : ℕ => log (n : ℝ)) hNM

theorem prime_recip_sq_tail_general (K N : ℕ) (hK : 1 ≤ K) :
    ∑ p ∈ (Icc (K + 1) N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / (K : ℝ) := by
  by_cases hKN : K ≤ N
  · have hs : Icc (K + 1) N = Ioc K N := Icc_succ_left_eq_Ioc K N
    rw [hs]
    simp only [one_div]
    calc
      _ ≤ ∑ i ∈ Ioc K N, ((i : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ (K : ℝ)⁻¹ - (N : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by omega) hKN
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Icc_eq_empty (by omega), filter_empty, sum_empty]
    positivity

private theorem powerful_as_square_mul_cube {u : ℕ} (hu : 0 < u)
    (h : ∀ p ∈ u.primeFactors, p ^ 2 ∣ u) :
    ∃ a b : ℕ, a ∈ Icc 1 u ∧ b ∈ Icc 1 u ∧ a ^ 2 * b ^ 3 = u := by
  -- Put one cube into b³ for each odd exponent and halve the remainder.
  let a := ∏ p ∈ u.primeFactors, p ^ ((u.factorization p - 3 * (u.factorization p % 2)) / 2)
  let b := ∏ p ∈ u.primeFactors, p ^ (u.factorization p % 2)
  have hab : a ^ 2 * b ^ 3 = u := by
    dsimp [a, b]
    rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hu.ne').symm
    refine prod_congr rfl fun p hp => ?_
    have he := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hu.ne').1 (h p hp)
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  have ha : a ∣ u := hab ▸ (dvd_pow_self a (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hb : b ∣ u := hab ▸ (dvd_pow_self b (by decide : 3 ≠ 0)).trans (dvd_mul_left _ _)
  exact ⟨a, b, mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos ha hu, Nat.le_of_dvd hu ha⟩,
    mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hb hu, Nat.le_of_dvd hu hb⟩, hab⟩

private theorem powerful_sum_le (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ u ∈ (Icc 1 N).filter (fun u => ∀ p ∈ u.primeFactors, p ^ 2 ∣ u), f u ≤
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, f (a ^ 2 * b ^ 3) := by
  let g : ℕ × ℕ → ℕ := fun ab => ab.1 ^ 2 * ab.2 ^ 3
  let s := (Icc 1 N) ×ˢ (Icc 1 N)
  calc
    _ ≤ ∑ u ∈ s.image g, f u := by
      refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hf u)
      obtain ⟨⟨hu₁, huN⟩, hp⟩ := mem_filter.1 hu |>.imp_left mem_Icc.1
      obtain ⟨a, b, ha, hb, hab⟩ := powerful_as_square_mul_cube hu₁ hp
      exact mem_image.2 ⟨(a, b), mem_product.2 ⟨Icc_subset_Icc_right huN ha,
        Icc_subset_Icc_right huN hb⟩, hab⟩
    _ ≤ ∑ ab ∈ s, f (g ab) := sum_image_le_of_nonneg (fun u _ => hf u)
    _ = _ := sum_product ..

private theorem sum_log_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * log N - N ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) ∧
      ∑ n ∈ Icc 1 N, log (n : ℝ) ≤ (N : ℝ) * log N := by
  constructor
  · have hi : ∫ t in (1 : ℝ)..(N : ℝ), log t ≤ ∑ n ∈ Ico 1 N, log ((n : ℝ) + 1) := by
      simpa using MonotoneOn.integral_le_sum_Ico hN
        (f := log) (strictMonoOn_log.mono (fun _ hx =>
          lt_of_lt_of_le (by norm_num : (0 : ℝ) < (↑(1 : ℕ) : ℝ)) hx.1)).monotoneOn
    rw [integral_log] at hi
    simp only [log_one, mul_zero] at hi
    rw [← add_sum_Ioc_eq_sum_Icc hN, Nat.cast_one, log_one, zero_add]
    have he : ∑ n ∈ Ico 1 N, log ((n : ℝ) + 1) = ∑ n ∈ Ioc 1 N, log (n : ℝ) := by
      rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add']
      simp only [Nat.cast_add, Nat.cast_one]
    linarith
  · calc
      _ ≤ ∑ n ∈ Icc 1 N, log (N : ℝ) := by
        refine sum_le_sum fun n hn => log_le_log ?_ ?_
        · exact_mod_cast (mem_Icc.1 hn).1
        · exact_mod_cast (mem_Icc.1 hn).2
      _ = _ := by simp

private theorem mangoldt_first {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, Λ n / (n : ℝ) - log (N : ℝ)| ≤ log 4 + 4 := by
  -- The floor losses in the divisor sum for log(N!) are bounded by ψ(N).
  let S := ∑ n ∈ Icc 1 N, Λ n / (n : ℝ)
  let E := ∑ n ∈ Icc 1 N, Λ n * ((N : ℝ) / (n : ℝ) - (N / n : ℕ))
  have he : (N : ℝ) * S = (∑ n ∈ Icc 1 N, log (n : ℝ)) + E := by
    have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N
    rw [ArithmeticFunction.vonMangoldt_mul_zeta] at h
    change (∑ n ∈ Icc 1 N, log (n : ℝ)) = ∑ n ∈ Icc 1 N, Λ n * (N / n : ℕ) at h
    simp only [S, E, h, mul_sum, mul_sub, sum_sub_distrib, add_sub_cancel]
    apply sum_congr rfl
    intro n _
    ring
  have hfloor (n : ℕ) : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n ∧
      (N : ℝ) / n ≤ (N / n : ℕ) + 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  have he₀ : 0 ≤ E := sum_nonneg fun n _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.2 (hfloor n).1)
  have he₁ : E ≤ (log 4 + 4) * N := calc
    _ ≤ ∑ n ∈ Icc 1 N, Λ n := by
      refine sum_le_sum fun n _ => ?_
      simpa using mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (hfloor n).2)
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    _ = Chebyshev.psi (N : ℝ) := by rw [Chebyshev.psi, Nat.floor_natCast]; rfl
    _ ≤ _ := Chebyshev.psi_le_const_mul_self (by positivity)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hl, hh⟩ := sum_log_bounds hN
  change |S - log (N : ℝ)| ≤ _
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    have hc : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
    nlinarith
  · apply le_of_mul_le_mul_left _ hn
    linarith

private theorem nonprime_powerful {n : ℕ} (hp : IsPrimePow n) (hn : ¬ n.Prime) :
    ∀ p ∈ n.primeFactors, p ^ 2 ∣ n := by
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hp
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have : k = 1 := by omega
    exact hn (by simpa [this] using hq)
  intro p hp
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.1 hp
  have he := (Nat.prime_dvd_prime_iff_eq hp' hq).1 (hp'.dvd_of_dvd_pow hd)
  exact he ▸ pow_dvd_pow q hk₂

private theorem prime_power_error :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ,
      (∑ n ∈ Icc 1 N, Λ n / (n : ℝ)) -
        (∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ)) ∈ Set.Icc 0 D := by
  let T (s : ℝ) := ∑' n : ℕ, 1 / (n : ℝ) ^ s
  refine ⟨4 * (T (3 / 2) * T (9 / 4)), by positivity, fun N => ?_⟩
  have he : (∑ n ∈ Icc 1 N, Λ n / (n : ℝ)) -
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ)) =
      ∑ n ∈ (Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime), Λ n / (n : ℝ) := by
    classical
    simp only [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · simp [hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
    by_cases hp : IsPrimePow n
    · simp [hn, hp]
    simp [hn, hp, ArithmeticFunction.vonMangoldt_apply]
  rw [he]
  refine ⟨sum_nonneg fun _ _ => by positivity, ?_⟩
  have hs (s : ℝ) (hs : 1 < s) :
      ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ^ s ≤ T s :=
    (Real.summable_one_div_nat_rpow.2 hs).sum_le_tsum _ (fun _ _ => by positivity)
  calc
    _ ≤ ∑ n ∈ (Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n),
          4 * (1 / (n : ℝ) ^ (3 / 4 : ℝ)) := by
      refine (sum_le_sum fun n hn => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_filter.2 ⟨(mem_filter.1 hn).1,
          nonprime_powerful (mem_filter.1 hn).2.1 (mem_filter.1 hn).2.2⟩)
        (fun _ _ _ => by positivity))
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hn).1).1
      calc
        _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
            (log_natCast_le_rpow_div n (by norm_num))) hn'.le
        _ = _ := by
          rw [show (n : ℝ) ^ (1 / 4 : ℝ) = ((n : ℝ) ^ (3 / 4 : ℝ))⁻¹ * (n : ℝ) from by
            rw [← rpow_neg hn'.le, ← rpow_add_one hn'.ne']
            norm_num]
          field_simp
    _ ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
          4 * (1 / ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) :=
      powerful_sum_le N _ (fun _ => by positivity)
    _ = 4 * ((∑ a ∈ Icc 1 N, 1 / (a : ℝ) ^ (3 / 2 : ℝ)) *
          ∑ b ∈ Icc 1 N, 1 / (b : ℝ) ^ (9 / 4 : ℝ)) := by
      have h (a b : ℕ) : 1 / ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
          (1 / (a : ℝ) ^ (3 / 2 : ℝ)) * (1 / (b : ℝ) ^ (9 / 4 : ℝ)) := by
        push_cast
        rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul a.cast_nonneg,
          ← rpow_natCast_mul b.cast_nonneg, one_div_mul_one_div]
        norm_num
      simp_rw [h, ← mul_assoc, ← mul_sum, ← sum_mul]
      rw [← mul_sum]
    _ ≤ _ := by
      gcongr
      · exact hs _ (by norm_num)
      · exact hs _ (by norm_num)

theorem mertens_first_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ) - log (N : ℝ)| ≤ C := by
  obtain ⟨D, hD, h⟩ := prime_power_error
  refine ⟨log 4 + 4 + D, by positivity, fun N hN => ?_⟩
  have hm := abs_le.1 (mangoldt_first hN)
  obtain ⟨hl, hu⟩ := h N
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem mertens_first_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ) ≤ C * log (N : ℝ) := by
  obtain ⟨C, hC, h⟩ := mertens_first_bounded
  have h₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine ⟨1 + C / log 2, by positivity, fun N hN => ?_⟩
  have hm := (abs_le.1 (h N (by omega))).2
  have hl : log (2 : ℝ) ≤ log (N : ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast hN)
  have hc : C ≤ (C / log 2) * log (N : ℝ) := by
    calc
      C = (C / log 2) * log 2 := (div_mul_cancel₀ _ h₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  linarith

private theorem log_increment_bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (x⁻¹ - y⁻¹) * x ≤ log y - log x ∧ log y - log x ≤ (x⁻¹ - y⁻¹) * y := by
  have hy := hx.trans_le hxy
  have hl := log_le_sub_one_of_pos (div_pos hx hy)
  have hu := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at hl
  rw [log_div hy.ne' hx.ne'] at hu
  rw [sub_mul, inv_mul_cancel₀ hx.ne', inv_mul_eq_div, sub_mul, inv_mul_cancel₀ hy.ne',
    inv_mul_eq_div]
  exact ⟨by linarith, hu⟩

theorem mertens_second_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      |∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) - log (log (N : ℝ))| ≤ C := by
  obtain ⟨C, hC, hfirst⟩ := mertens_first_bounded
  let g (n : ℕ) := if n.Prime then log (n : ℝ) / (n : ℝ) else 0
  let A (n : ℕ) := ∑ i ∈ range (n + 1), g i
  let L (n : ℕ) := log (n : ℝ)
  let w (n : ℕ) := (L n)⁻¹
  let d (n : ℕ) := w n - w (n + 1)
  have hL {n : ℕ} (hn : 2 ≤ n) : 0 < L n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hw {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) : w n ≤ w m :=
    inv_anti₀ (hL hm) (log_le_log (by positivity) (by exact_mod_cast hmn))
  have hA (n : ℕ) (hn : 2 ≤ n) : |A n - L n| ≤ C := by
    have he : A n = ∑ p ∈ (Icc 1 n).filter Nat.Prime, log (p : ℝ) / (p : ℝ) := by
      change (∑ i ∈ range (n + 1), g i) = _
      rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega), Ico_add_one_right_eq_Icc]
      simp [g, sum_filter]
    rw [he]
    exact hfirst n (by omega)
  refine ⟨1 + (2 * C + log 2) * w 2 + |log (L 2)|, by
    have : 0 < w 2 := inv_pos.2 (hL le_rfl)
    positivity, fun N hN => ?_⟩
  have h₂N : 2 ≤ N := by omega
  have hparts :
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        w N * A N + ∑ n ∈ Ico 2 N, d n * A n := by
    have hzero : (∑ i ∈ range 2, g i) = 0 := by simp [g, sum_range_succ]
    have h := sum_Ico_by_parts w g (show 2 < N + 1 by omega)
    simp only [add_tsub_cancel_right, smul_eq_mul, hzero, mul_zero, sub_zero] at h
    rw [sub_eq_add_neg, ← sum_neg_distrib] at h
    simp only [← neg_mul, neg_sub] at h
    rw [← h]
    have hs : (Icc 1 N).filter Nat.Prime = (Ico 2 (N + 1)).filter Nat.Prime := by
      ext n
      simp only [mem_filter, mem_Icc, mem_Ico]
      constructor <;> intro ⟨⟨_, hn⟩, hp⟩ <;> exact ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩
    rw [hs, sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : n.Prime
    · simp only [g, hp, if_true]
      change _ = (L n)⁻¹ * (L n / (n : ℝ))
      rw [← mul_div_assoc, inv_mul_cancel₀ (hL hp.two_le).ne']
    · simp [g, hp]
  have hstep (n : ℕ) (hn : n ∈ Ico 2 N) :
      |d n * A n - (log (L (n + 1)) - log (L n))| ≤ (C + log 2) * d n := by
    have hn' := (mem_Ico.1 hn).1
    have hd : 0 ≤ d n := sub_nonneg.2 (hw hn' (Nat.le_succ n))
    have hmon : L n ≤ L (n + 1) := log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    obtain ⟨hl, hu⟩ := log_increment_bounds (hL hn') hmon
    change d n * L n ≤ _ at hl
    change _ ≤ d n * L (n + 1) at hu
    have hlog : L (n + 1) ≤ L n + log 2 := by
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have h := log_le_log (x := ((n + 1 : ℕ) : ℝ)) (y := (n : ℝ) * 2)
        (by positivity) (by push_cast; linarith)
      rwa [log_mul (by positivity) (by norm_num)] at h
    obtain ⟨hlo, hhi⟩ := abs_le.1 (hA n hn')
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hlog hd, mul_le_mul_of_nonneg_left hlo hd]
    · linarith [mul_le_mul_of_nonneg_left hhi hd, show 0 ≤ d n * log 2 by positivity]
  have ht : ∑ n ∈ Ico 2 N, d n = w 2 - w N := by
    simpa only [d, neg_sub_neg] using sum_Ico_sub (fun n => -w n) h₂N
  have ht' : ∑ n ∈ Ico 2 N, (log (L (n + 1)) - log (L n)) = log (L N) - log (L 2) :=
    sum_Ico_sub (fun n => log (L n)) h₂N
  have hsum : |(∑ n ∈ Ico 2 N, d n * A n) - (log (L N) - log (L 2))| ≤ (C + log 2) * w 2 := by
    rw [← ht', ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hstep).trans ?_)
    rw [← mul_sum, ht]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.2 (hL h₂N).le)) (by positivity)
  have hboundary : |w N * A N| ≤ 1 + C * w 2 := by
    have ha : 0 ≤ A N := sum_nonneg fun n _ => by dsimp [g]; split_ifs <;> positivity
    have hw₀ : 0 ≤ w N := inv_nonneg.2 (hL h₂N).le
    have hw₁ : w N * L N = 1 := inv_mul_cancel₀ (hL h₂N).ne'
    rw [abs_of_nonneg (mul_nonneg hw₀ ha)]
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 (hA N h₂N)).2 hw₀,
      mul_le_mul_of_nonneg_left (hw (m := 2) le_rfl h₂N) hC.le]
  rw [hparts]
  change |w N * A N + (∑ n ∈ Ico 2 N, d n * A n) - log (L N)| ≤ _
  have he : w N * A N + (∑ n ∈ Ico 2 N, d n * A n) - log (L N) =
      w N * A N + ((∑ n ∈ Ico 2 N, d n * A n) - (log (L N) - log (L 2))) - log (L 2) :=
    by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  have h := abs_add_le (w N * A N)
    ((∑ n ∈ Ico 2 N, d n * A n) - (log (L N) - log (L 2)))
  linarith only [h, hsum, hboundary]

def middlePrimes (N : ℕ) : Finset ℕ :=
  (Icc (Nat.floor (log (log (N : ℝ)) ^ 12) + 1)
    (Nat.floor ((N : ℝ) ^ ((log (log (N : ℝ)) ^ 16)⁻¹)))).filter Nat.Prime

def middleMass (N : ℕ) : ℝ := ∑ p ∈ middlePrimes N, (1 : ℝ) / (p : ℝ)

private abbrev logLog (N : ℕ) := log (log (N : ℝ))
private abbrev middleLo (N : ℕ) := Nat.floor (logLog N ^ 12)
private abbrev middleHi (N : ℕ) := Nat.floor ((N : ℝ) ^ ((logLog N ^ 16)⁻¹))

private theorem logLog_tendsto : Tendsto logLog atTop atTop :=
  tendsto_log_atTop.comp log_nat_tendsto

private theorem middle_bounds :
    ∀ᶠ N : ℕ in atTop, 3 ≤ middleLo N ∧ middleLo N ≤ middleHi N ∧
      log (middleHi N : ℝ) ≤ log (N : ℝ) / logLog N ^ 16 ∧
      logLog N - 16 * log (logLog N) - log 2 ≤ logLog (middleHi N) ∧
      logLog (middleHi N) ≤ logLog N - 16 * log (logLog N) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    logLog_tendsto.eventually_ge_atTop (max 3 (12 * (Nat.factorial 18 : ℝ)))] with N hN hlarge
  let t := logLog N
  let x := (N : ℝ) ^ ((t ^ 16)⁻¹)
  let K := middleLo N
  let U := middleHi N
  have ht3 : 3 ≤ t := (le_max_left _ _).trans hlarge
  have ht : 0 < t := by linarith
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hln : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hexp : exp t = log (N : ℝ) := exp_log hln
  have hlogx : log x = log (N : ℝ) / t ^ 16 := by
    rw [show log x = _ from log_rpow hn _, div_eq_inv_mul]
  have hloglogx : log (log x) = t - 16 * log t := by
    rw [hlogx, log_div hln.ne' (by positivity), log_pow]
    rfl
  -- After taking logs, one term of the exponential series separates the cutoffs.
  have hx : t ^ 12 ≤ x := by
    apply (le_rpow_iff_log_le (by positivity : 0 < t ^ 12) hn).2
    rw [log_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < t ^ 16), ← hexp]
    norm_num only [Nat.cast_ofNat]
    have hlt : log t ≤ t := (log_le_sub_one_of_pos ht).trans (sub_le_self _ zero_le_one)
    calc
      _ ≤ 12 * t ^ 17 := by
        nlinarith only [mul_le_mul_of_nonneg_right hlt (show 0 ≤ 12 * t ^ 16 by positivity)]
      _ ≤ t ^ 18 / (Nat.factorial 18 : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial 18 : ℝ)), pow_succ' t 17]
        have h := (le_max_right (3 : ℝ) (12 * (Nat.factorial 18 : ℝ))).trans hlarge
        nlinarith only [mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 17)]
      _ ≤ _ := Real.pow_div_factorial_le_exp t ht.le 18
  have hK : 3 ≤ K := (Nat.le_floor_iff' (by decide : (3 : ℕ) ≠ 0)).2
    (ht3.trans (le_self_pow₀ (by linarith) (by decide)))
  have hKU : K ≤ U := Nat.floor_mono hx
  have hU : (2 : ℝ) ≤ U := by exact_mod_cast (show 2 ≤ U by omega)
  have hlogU : 0 < log (U : ℝ) := log_pos (by linarith)
  have hlog_upper : log (U : ℝ) ≤ log x :=
    log_le_log (by linarith) (Nat.floor_le (by positivity : 0 ≤ x))
  have hlog_lower : log x ≤ 2 * log (U : ℝ) := by
    have h : x < (U : ℝ) + 1 := Nat.lt_floor_add_one x
    calc
      _ ≤ log ((U : ℝ) ^ 2) := log_le_log (by positivity : 0 < x) (by
        nlinarith only [h, hU, mul_nonneg (show 0 ≤ (U : ℝ) - 2 by linarith) (Nat.cast_nonneg U)])
      _ = _ := log_pow _ 2
  have hlo := log_le_log (hlogU.trans_le hlog_upper) hlog_lower
  rw [hloglogx, log_mul (by norm_num) hlogU.ne'] at hlo
  have hhi := log_le_log hlogU hlog_upper
  rw [hloglogx] at hhi
  exact ⟨hK, hKU, hlog_upper.trans_eq hlogx, by linarith, hhi⟩

theorem middleMass_sub_log_log_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |middleMass N - log (log (N : ℝ))| ≤ C * log (log (log (N : ℝ))) := by
  obtain ⟨C, hC, hM⟩ := mertens_second_bounded
  refine ⟨28 + 2 * C + log 2, by positivity, ?_⟩
  filter_upwards [middle_bounds, (tendsto_log_atTop.comp logLog_tendsto).eventually_ge_atTop 1]
    with N ⟨hK, hKU, _, hlo, hhi⟩ ht
  let K := middleLo N
  let U := middleHi N
  let t := logLog N
  let S (n : ℕ) := ∑ p ∈ (Icc 1 n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  have hK' : (1 : ℝ) < K := by exact_mod_cast (show 1 < K from lt_of_lt_of_le (by decide) hK)
  have hlogK : logLog K ≤ 12 * log t := calc
    _ ≤ log (K : ℝ) := (log_le_sub_one_of_pos (log_pos hK')).trans (sub_le_self _ zero_le_one)
    _ ≤ log (t ^ 12) := log_le_log (by linarith) (Nat.floor_le (by positivity))
    _ = _ := log_pow _ _
  have hs : middleMass N = S U - S K :=
    (sum_filtered_Icc_split _ Nat.Prime (show 1 ≤ K by omega) hKU).symm
  have hSK : 0 ≤ S K := sum_nonneg fun _ _ => by positivity
  have hKhi : S K - logLog K ≤ C := (abs_le.1 (hM K hK)).2
  have ⟨hUlo, hUhi⟩ := abs_le.1 (hM U (hK.trans hKU))
  change t - 16 * log t - log 2 ≤ logLog U at hlo
  change logLog U ≤ t - 16 * log t at hhi
  change 1 ≤ log t at ht
  have hc := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * C + log 2 by positivity)
  change |middleMass N - t| ≤ (28 + 2 * C + log 2) * log t
  rw [hs, abs_le]
  exact ⟨by linarith only [hlo, hlogK, hKhi, hUlo, hc],
    by linarith only [hhi, hSK, hUhi, hc, hC, ht, log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]⟩

theorem middlePrimes_sum_log_div_sub_one :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ p ∈ middlePrimes N, log (p : ℝ) / ((p : ℝ) - 1) ≤
        C * log (N : ℝ) / (log (log (N : ℝ))) ^ 16 := by
  obtain ⟨C, hC, hM⟩ := mertens_first_le
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [middle_bounds] with N ⟨hK, hKU, hU, _, _⟩
  let U := middleHi N
  have hs : middlePrimes N ⊆ (Icc 1 U).filter Nat.Prime :=
    filter_subset_filter _ (Icc_subset_Icc_left (Nat.succ_pos _))
  calc
    _ ≤ ∑ p ∈ middlePrimes N, 2 * (log (p : ℝ) / (p : ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      have hp₂ : (2 : ℝ) ≤ p := by
        exact_mod_cast (mem_filter.1 (hs hp)).2.two_le
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      have hl := log_nonneg (show (1 : ℝ) ≤ p by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left
        (show (p : ℝ) ≤ 2 * ((p : ℝ) - 1) by linarith) hl]
    _ = 2 * ∑ p ∈ middlePrimes N, log (p : ℝ) / (p : ℝ) := (mul_sum ..).symm
    _ ≤ 2 * ∑ p ∈ (Icc 1 U).filter Nat.Prime, log (p : ℝ) / (p : ℝ) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
        (by norm_num)
    _ ≤ 2 * (C * log (U : ℝ)) :=
      mul_le_mul_of_nonneg_left (hM U (by omega)) (by norm_num)
    _ = (2 * C) * log (U : ℝ) := (mul_assoc ..).symm
    _ ≤ (2 * C) * (log (N : ℝ) / logLog N ^ 16) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := (mul_div_assoc ..).symm

theorem middlePrimes_sum_inv_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∑ p ∈ middlePrimes N, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ C / (log (log (N : ℝ))) ^ 12 := by
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [middle_bounds, logLog_tendsto.eventually_ge_atTop 3] with N ⟨hK, _, _, _, _⟩ ht
  let t := logLog N
  let K := middleLo N
  have ht' : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  refine (prime_recip_sq_tail_general K (middleHi N) (by omega)).trans ?_
  have hf : t ^ 12 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  apply (div_le_div_iff₀ (zero_lt_one.trans_le hK') (by positivity : 0 < t ^ 12)).2
  linarith

end
end Erdos538
