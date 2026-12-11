import Erdos538.Defs
import Erdos538.Mertens
import Erdos538.SimplexTuran
import Erdos538.HarmonicTransfer
import Erdos538.CentralWindow

open Asymptotics Filter

namespace Erdos538

open Real
open scoped Topology

private theorem log_log_nat_tendsto :
    Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem harmonic_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicReal N := by
  have h : (1 : ℝ) / (1 : ℕ) ≤ harmonicReal N :=
    Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
      (fun _ _ => by positivity) (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)
  norm_num at h
  linarith

theorem erdos_538_quantitative :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - erdos_538.answer r N| ≤
        C * deltaErr (Real.log (Real.log (N : ℝ))) * erdos_538.answer r N := by
  obtain ⟨C_v, hCv, hv⟩ := middleMass_sub_log_log_le
  obtain ⟨C_u, hCu, hu⟩ := maxMass_div_harmonic_le
  obtain ⟨C_h, C_l, hCh, hCl, hlow⟩ := smoothedTuranShift_le_maxMass_div_harmonic
  obtain ⟨C_w, t_w, hCw, _, hwin⟩ := smoothedTuranShift_approx C_v C_h hCv.le hCh.le
  obtain ⟨C_f, t_f, hCf, _, hent⟩ := exp_neg_mul_entireF_approx
  obtain ⟨t_b, ht_b, hbase⟩ := smoothedTuran_lower_bound
  obtain ⟨C_m, hCm, hharm⟩ := harmonicReal_sub_log_bounded
  let K := C_w + 16 * (C_u + C_l)
  refine ⟨2 * (2 * K + C_m + C_f), by unfold K; positivity, ?_⟩
  have hsmall := (deltaErr_tendsto_zero.comp log_log_nat_tendsto).const_mul C_f
  rw [mul_zero] at hsmall
  filter_upwards [hv, hu, hlow, eventually_ge_atTop (2 : ℕ),
    log_log_nat_tendsto.eventually_ge_atTop (max t_b (max t_w t_f)),
    (tendsto_log_atTop.comp log_log_nat_tendsto).eventually_ge_atTop 1,
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    harmonicReal_mul_exp_neg_log_log_tendsto.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
    with N hvN huN ⟨h, hhN, hlN⟩ hN ht hl hs hA2
  intro r hr
  let t := log (log (N : ℝ))
  let H := harmonicReal N
  let E := erdos_538.answer r N
  let U := smoothedTuran r t
  let X := maxMass r N / H
  let Z := exp (-t) * E
  let B := H * exp (-t)
  change 1 ≤ log t at hl
  have htb : t_b ≤ t := (le_max_left ..).trans ht
  have htw : t_w ≤ t := (le_max_left ..).trans ((le_max_right ..).trans ht)
  have htf : t_f ≤ t := (le_max_right ..).trans ((le_max_right ..).trans ht)
  have ht4 : 4 ≤ t := ht_b.trans htb
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hH : 0 < H := harmonic_pos (by omega)
  have hU : 0 ≤ U := smoothedTuran_nonneg r ht0.le
  have hld : 0 ≤ deltaErr t := le_trans (by positivity) (one_div_le_deltaErr ht1 hl)
  have hpos : 0 ≤ deltaErr t * U := mul_nonneg hld hU
  have he (c : ℝ) (hc : 0 ≤ c) : c / t ^ 8 ≤ (16 * c) * (deltaErr t * U) := by
    calc
      _ ≤ c / t ^ 3 := div_le_div_of_nonneg_left hc (by positivity)
        (pow_le_pow_right₀ ht1 (by decide))
      _ = (16 * c) * ((1 / t) * (1 / (16 * t ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (one_div_le_deltaErr ht1 hl) (hbase t htb r hr) (by positivity) hld)
        (by positivity)
  have hup := hwin t htw (middleMass N) hvN 0
    (by simpa using mul_nonneg hCh.le (show 0 ≤ log t by linarith only [hl])) r hr
  change |smoothedTuran r (middleMass N) - U| ≤ _ at hup
  have hdn := hwin t htw (middleMass N) hvN h hhN r hr
  have hx : |X - U| ≤ K * (deltaErr t * U) := by
    have hupperN := huN r hr
    change X ≤ smoothedTuran r (middleMass N) + C_u / t ^ 8 at hupperN
    have hlowN := hlN r hr
    change smoothedTuranShift r h (middleMass N) - C_l / t ^ 8 ≤ X at hlowN
    rw [abs_le] at hup hdn ⊢
    constructor <;> dsimp only [K] <;> linarith only
      [hupperN, hlowN, hup.1, hup.2, hdn.1, hdn.2, he C_u hCu.le, he C_l hCl.le,
       mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCu.le) hpos,
       mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCl.le) hpos]
  have hz : |Z - U| ≤ C_f * (deltaErr t * U) := by
    refine (hent t htf r hr).trans ?_
    rw [show C_f / t = C_f * (1 / t) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (one_div_le_deltaErr ht1 hl) hU) hCf.le
  have hzlo : U ≤ 2 * Z := by
    have hp := mul_le_mul_of_nonneg_right (le_of_lt hs) hU
    have hh := (abs_le.mp hz).1
    change (C_f * deltaErr t) * U ≤ (1 / 2) * U at hp
    linarith only [hp, hh]
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hb : |B - 1| ≤ C_m * deltaErr t := by
    have hEq : B - 1 = (H - log (N : ℝ)) * exp (-t) := by
      have hh : log (N : ℝ) * exp (-t) = 1 := by
        rw [exp_neg, show t = log (log (N : ℝ)) from rfl, exp_log hlog, mul_inv_cancel₀ hlog.ne']
      linarith only [hh, show B = H * exp (-t) from rfl,
        sub_mul H (log (N : ℝ)) (exp (-t))]
    have hd : exp (-t) ≤ deltaErr t := (calc
      exp (-t) = 1 / exp t := by rw [exp_neg, one_div]
      _ ≤ 1 / t := one_div_le_one_div_of_le ht0 (by linarith [add_one_le_exp t])
      _ ≤ _ := one_div_le_deltaErr ht1 hl)
    rw [hEq, abs_mul, abs_of_nonneg (exp_nonneg _)]
    exact mul_le_mul (hharm N (by omega)) hd (exp_nonneg _) hCm.le
  have hB : 0 ≤ B := mul_nonneg hH.le (exp_nonneg _)
  have hBX : B * X = exp (-t) * maxMass r N := by
    dsimp [B, X]
    field_simp [hH.ne']
  have hb2 : B ≤ 2 := le_of_lt hA2
  have hdiff : |B * X - Z| ≤ (2 * K + C_m + C_f) * (deltaErr t * U) := calc
    _ ≤ |B * X - B * U| + |B * U - U| + |U - Z| :=
      (abs_sub_le _ U _).trans (add_le_add (abs_sub_le _ (B * U) _) le_rfl)
    _ = B * |X - U| + |B - 1| * U + |Z - U| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hB, ← sub_one_mul, abs_mul, abs_of_nonneg hU, abs_sub_comm U Z]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hb hU
      have hx' := mul_le_mul hb2 hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hh, hx', hz]
  have hres := hdiff.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hzlo hld) (show 0 ≤ 2 * K + C_m + C_f by unfold K; positivity))
  rw [hBX, show Z = exp (-t) * E from rfl, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)] at hres
  change _ ≤ (2 * (2 * K + C_m + C_f)) * deltaErr t * E
  apply le_of_mul_le_mul_left _ (exp_pos (-t))
  convert hres using 1
  ring

theorem erdos_538 : ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] erdos_538.answer r := by
  intro r hr
  obtain ⟨C, _, hC⟩ := erdos_538_quantitative
  apply IsLittleO.of_bound
  intro ε hε
  have ht := (deltaErr_tendsto_zero.comp log_log_nat_tendsto).const_mul C
  rw [mul_zero] at ht
  filter_upwards [hC, ht.eventually (gt_mem_nhds hε),
    log_log_nat_tendsto.eventually_ge_atTop 0] with N hN hδ htN
  have hp : 0 < erdos_538.answer r N := entireF_pos r htN
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_pos hp]
  exact (hN r hr).trans (mul_le_mul_of_nonneg_right (le_of_lt hδ) hp.le)

end Erdos538
