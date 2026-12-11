import Erdos538.Defs
import Erdos538.SimplexTuran
import Erdos538.HarmonicTransfer

namespace Erdos538

open Finset Filter Real
open Asymptotics
open scoped Topology

noncomputable section

def deltaErr (t : ℝ) : ℝ := (log t) ^ ((3 : ℝ) / 2) / sqrt t

theorem deltaErr_tendsto_zero : Tendsto deltaErr atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  exact h.congr fun t => by simp [deltaErr, sqrt_eq_rpow]

theorem one_div_le_deltaErr {t : ℝ} (ht : 1 ≤ t) (hlog : 1 ≤ log t) :
    1 / t ≤ deltaErr t := by
  have hs : sqrt t ≤ t := (sqrt_le_left (by linarith)).2 (by nlinarith)
  have hl : 1 ≤ (log t) ^ ((3 : ℝ) / 2) := one_le_rpow hlog (by norm_num)
  exact (one_div_le_one_div_of_le (sqrt_pos.2 (by linarith)) hs).trans
    (div_le_div_of_nonneg_right hl (sqrt_nonneg _))

def poissonWeight (v : ℝ) (j : ℕ) : ℝ :=
  exp (-v) * v ^ j / (j.factorial : ℝ)

private theorem poisson_nonneg {v : ℝ} (hv : 0 ≤ v) (j : ℕ) : 0 ≤ poissonWeight v j := by
  unfold poissonWeight
  positivity

private theorem poisson_pos {v : ℝ} (hv : 0 < v) (j : ℕ) : 0 < poissonWeight v j := by
  unfold poissonWeight
  positivity

private theorem poisson_mgf (v θ : ℝ) :
    HasSum (fun j : ℕ => exp (θ * j) * poissonWeight v j) (exp (v * (exp θ - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (v * exp θ)).mul_left (exp (-v))
  rw [← exp_eq_exp_ℝ, ← exp_add, show -v + v * exp θ = v * (exp θ - 1) by ring] at h
  have he (j : ℕ) : exp (θ * j) * poissonWeight v j =
      exp (-v) * ((v * exp θ) ^ j / (j.factorial : ℝ)) := by
    rw [poissonWeight, mul_pow, ← exp_nat_mul, mul_comm (j : ℝ) θ]
    ring
  simpa only [he] using h

private theorem poisson_sum (v : ℝ) : HasSum (poissonWeight v) 1 := by
  simpa using poisson_mgf v 0

private theorem sum_cut {f : ℕ → ℝ} (hf : Summable f) (P : ℕ → Prop) [DecidablePred P]
    (hn : ∀ j, 0 ≤ f j) : Summable (fun j => if P j then f j else 0) :=
  hf.of_nonneg_of_le (fun j => by split <;> simp_all) (fun j => by split <;> simp_all)

private theorem poisson_markov {v θ a : ℝ} (hv : 0 ≤ v) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ j : ℕ, P j → a ≤ θ * j) :
    (∑' j, if P j then poissonWeight v j else 0) ≤ exp (v * (exp θ - 1) - a) := by
  have hs := (poisson_mgf v θ).mul_left (exp (-a))
  rw [← exp_add, show -a + v * (exp θ - 1) = v * (exp θ - 1) - a by ring] at hs
  rw [← hs.tsum_eq]
  apply (sum_cut (poisson_sum v).summable P (poisson_nonneg hv)).tsum_le_tsum _ hs.summable
  intro j
  rw [← mul_assoc, ← exp_add]
  split_ifs with hj
  · apply le_mul_of_one_le_left (poisson_nonneg hv j)
    rw [one_le_exp_iff]
    linarith [h j hj]
  · exact mul_nonneg (exp_nonneg _) (poisson_nonneg hv j)

theorem poisson_upper_tail {v W : ℝ} (hW : 0 < W) (hWv : W ≤ v / 2) :
    (∑' j : ℕ, if v + W ≤ (j : ℝ) then poissonWeight v j else 0) ≤
      exp (-W ^ 2 / (4 * v)) := by
  have hv : 0 < v := by linarith
  let θ := W / (2 * v)
  have hθ : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  refine (poisson_markov hv.le _ (fun j hj => mul_le_mul_of_nonneg_left hj hθ)).trans
    (exp_le_exp.mpr ?_)
  have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (x := θ)
    (by rwa [abs_of_nonneg hθ]))).2
  calc
    v * (exp θ - 1) - θ * (v + W) ≤ v * θ ^ 2 - θ * W := by
      nlinarith only [mul_le_mul_of_nonneg_left he hv.le]
    _ = _ := by dsimp [θ]; field_simp; ring

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f (z : ℝ) := 1 - z + z ^ 2 / 2 - exp (-z)
  have hd (z : ℝ) : HasDerivAt f (-1 + z + exp (-z)) z := by
    unfold f
    convert (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).add
      (((hasDerivAt_id z).pow 2).div_const 2)).sub (((hasDerivAt_id z).neg).exp) using 1 <;> try rfl
    norm_num [Pi.neg_apply]
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      (fun z _ => by rw [(hd z).deriv]; linarith [add_one_le_exp (-z)])
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at h
  exact sub_nonneg.mp h

theorem poisson_lower_tail {v W : ℝ} (hW : 0 < W) (hWv : W ≤ v / 2) :
    (∑' j : ℕ, if (j : ℝ) ≤ v - W then poissonWeight v j else 0) ≤
      exp (-W ^ 2 / (2 * v)) := by
  have hv : 0 < v := by linarith
  let x := W / v
  have hx : 0 ≤ x := by positivity
  refine (poisson_markov hv.le _ (fun j hj => mul_le_mul_of_nonpos_left hj (neg_nonpos.mpr hx))).trans
    (exp_le_exp.mpr ?_)
  calc
    v * (exp (-x) - 1) - (-x) * (v - W) ≤ v * x ^ 2 / 2 - x * W := by
      nlinarith only [mul_le_mul_of_nonneg_left (exp_neg_le_quadratic hx) hv.le]
    _ = _ := by dsimp [x]; field_simp; ring

private def width (t : ℝ) : ℝ := 20 * sqrt (t * log t)

private theorem window_eventually (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ t : ℝ in atTop, 4 ≤ t ∧ 1 ≤ log t ∧
      width t ≤ t / 4 ∧ A * log t ≤ width t / 20 := by
  have h := (isLittleO_log_id_atTop.bound (show 0 < (6400 + A ^ 2)⁻¹ by positivity))
  filter_upwards [h, eventually_ge_atTop (4 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1]
    with t ht ht4 hl
  have ht0 : 0 < t := by linarith
  have hl0 : 0 ≤ log t := by linarith
  change ‖log t‖ ≤ (6400 + A ^ 2)⁻¹ * ‖t‖ at ht
  rw [norm_of_nonneg hl0, norm_of_nonneg ht0.le, inv_mul_eq_div,
    le_div_iff₀ (show 0 < 6400 + A ^ 2 by positivity)] at ht
  have hs := sq_sqrt (mul_nonneg ht0.le hl0)
  have hw : width t ^ 2 = 400 * (t * log t) := by unfold width; nlinarith only [hs]
  have h₁ : 6400 * log t ≤ t := by nlinarith only [ht, mul_nonneg (sq_nonneg A) hl0]
  have h₂ : A ^ 2 * log t ≤ t := by nlinarith only [ht, hl0]
  refine ⟨ht4, hl, (sq_le_sq₀ (by unfold width; positivity) (by positivity)).1 ?_, ?_⟩
  · rw [hw]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ ht0.le]
  · change A * log t ≤ 20 * sqrt (t * log t) / 20
    rw [mul_div_cancel_left₀ _ (by norm_num)]
    apply (sq_le_sq₀ (mul_nonneg hA hl0) (sqrt_nonneg _)).1
    rw [hs]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hl0]

private theorem poisson_window_tail {t v : ℝ} {h : ℕ}
    (ht : 4 ≤ t) (hl : 1 ≤ log t) (hw : width t ≤ t / 4)
    (hc : |v - t| + h ≤ width t / 20) :
    (∑' j : ℕ, if width t < |((j + h : ℕ) : ℝ) - t| then poissonWeight v j else 0)
      ≤ 2 / t ^ 10 := by
  let W := width t / 2
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < log t := by linarith
  have hW : 0 < W := by unfold W width; positivity
  have hclose := abs_le.mp (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg h)) hc)
  have hv : 0 < v := by linarith
  have hWv : W ≤ v / 2 := by dsimp [W]; linarith
  have hWs : W ^ 2 = 100 * (t * log t) := by
    dsimp [W, width]
    nlinarith only [sq_sqrt (show 0 ≤ t * log t by positivity)]
  have htail (k : ℝ) (hk : k ≤ 4) (hk0 : 0 < k) : exp (-W ^ 2 / (k * v)) ≤ 1 / t ^ 10 := by
    rw [one_div, ← exp_log (pow_pos ht0 10), ← exp_neg, exp_le_exp, log_pow, neg_div,
      neg_le_neg_iff, le_div_iff₀ (mul_pos hk0 hv), hWs]
    have hv' : k * v ≤ 5 * t := (mul_le_mul_of_nonneg_right hk hv.le).trans (by linarith)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hv' hl0.le, mul_nonneg ht0.le hl0.le]
  have hu := poisson_upper_tail hW hWv
  have hd := poisson_lower_tail hW hWv
  refine (sum_cut (poisson_sum v).summable _ (poisson_nonneg hv.le)).tsum_le_tsum
    (g := fun j : ℕ => (if v + W ≤ (j : ℝ) then poissonWeight v j else 0) +
      (if (j : ℝ) ≤ v - W then poissonWeight v j else 0)) ?_
    ((sum_cut (poisson_sum v).summable _ (poisson_nonneg hv.le)).add
      (sum_cut (poisson_sum v).summable _ (poisson_nonneg hv.le))) |>.trans ?_
  · intro j
    by_cases hj : width t < |((j + h : ℕ) : ℝ) - t|
    · rw [if_pos hj, Nat.cast_add] at *
      rcases lt_abs.mp hj with hj | hj
      · have hj' : v + W ≤ j := by dsimp [W]; linarith [le_abs_self (v - t)]
        simp only [hj', if_true]
        split <;> linarith [poisson_nonneg hv.le j]
      · have hj' : (j : ℝ) ≤ v - W := by dsimp [W]; linarith [neg_abs_le (v - t), Nat.cast_nonneg (α := ℝ) h]
        simp only [hj', if_true]
        split <;> linarith [poisson_nonneg hv.le j]
    · rw [if_neg hj]
      split_ifs <;> linarith [poisson_nonneg hv.le j]
  · rw [Summable.tsum_add (sum_cut (poisson_sum v).summable _ (poisson_nonneg hv.le))
      (sum_cut (poisson_sum v).summable _ (poisson_nonneg hv.le)), show 2 / t ^ 10 = 1 / t ^ 10 + 1 / t ^ 10 by ring]
    exact add_le_add (hu.trans (htail 4 le_rfl (by norm_num))) (hd.trans (htail 2 (by norm_num) (by norm_num)))

private theorem smoothed_eq (r h : ℕ) (t : ℝ) :
    smoothedTuranShift r h t = ∑' j : ℕ, turanLim r (j + h) * poissonWeight t j := by
  rw [smoothedTuranShift, ← tsum_mul_left]
  exact tsum_congr fun j => by unfold poissonWeight; ring

private theorem smoothed_zero (r : ℕ) (t : ℝ) : smoothedTuranShift r 0 t = smoothedTuran r t := rfl

private theorem weighted_summable {v : ℝ} (hv : 0 ≤ v) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (ha' : ∀ j, a j ≤ 1) :
    Summable (fun j => a j * poissonWeight v j) :=
  (poisson_sum v).summable.of_nonneg_of_le (fun j => mul_nonneg (ha j) (poisson_nonneg hv j))
    (fun j => mul_le_of_le_one_left (poisson_nonneg hv j) (ha' j))

private theorem lower_at {t : ℝ} (ht : 4 ≤ t) (hl : 1 ≤ log t) (hw : width t ≤ t / 4)
    {r : ℕ} (hr : 2 ≤ r) : 1 / (16 * t ^ 2) ≤ smoothedTuran r t := by
  let P (j : ℕ) := width t < |(j : ℝ) - t|
  have ht0 : 0 < t := by linarith
  have hs := (poisson_sum t).summable
  have hsplit : (∑' j, if ¬ P j then poissonWeight t j else 0) +
      (∑' j, if P j then poissonWeight t j else 0) = 1 := by
    rw [← Summable.tsum_add (sum_cut hs _ (poisson_nonneg ht0.le))
      (sum_cut hs _ (poisson_nonneg ht0.le)), ← (poisson_sum t).tsum_eq]
    apply tsum_congr
    intro j
    by_cases hj : P j <;> simp [hj]
  have htail := poisson_window_tail (v := t) (h := 0) ht hl hw
    (by simp [width])
  simp only [Nat.add_zero] at htail
  have hpow : 4 ≤ t ^ 10 := ht.trans (le_self_pow₀ (by linarith) (by decide))
  have hh : 2 / t ^ 10 ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hc : (1 / 2 : ℝ) ≤ ∑' j, if ¬ P j then poissonWeight t j else 0 := by
    change (∑' j, if P j then poissonWeight t j else 0) ≤ _ at htail
    linarith only [hsplit, htail, hh]
  rw [← smoothed_zero, smoothed_eq]
  calc
    1 / (16 * t ^ 2) = (1 / (8 * t ^ 2)) * (1 / 2) := by ring
    _ ≤ (1 / (8 * t ^ 2)) * ∑' j, if ¬ P j then poissonWeight t j else 0 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by
      rw [← tsum_mul_left]
      refine ((sum_cut hs _ (poisson_nonneg ht0.le)).mul_left _).tsum_le_tsum ?_
        (weighted_summable ht0.le (turanLim_nonneg r) (turanLim_le_one r))
      intro j
      simp only [Nat.add_zero]
      by_cases hj : P j
      · simp only [hj, not_true_eq_false, if_false, mul_zero]
        exact mul_nonneg (turanLim_nonneg ..) (poisson_nonneg ht0.le j)
      · simp only [hj, not_false_eq_true, if_true]
        have hj' := abs_le.mp (le_of_not_gt (show ¬ width t < |(j : ℝ) - t| from hj))
        have hj1 : 1 ≤ j := by exact_mod_cast (show (1 : ℝ) ≤ j by linarith)
        have hj2 : (j : ℝ) ≤ 2 * t := by linarith
        apply mul_le_mul_of_nonneg_right _ (poisson_nonneg ht0.le j)
        apply le_trans _ (one_div_two_mul_sq_le_turanLim hr hj1)
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith only [(sq_le_sq₀ (Nat.cast_nonneg j) (show 0 ≤ 2 * t by positivity)).2 hj2]

theorem smoothedTuran_lower_bound : ∃ t₀ : ℝ, 4 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ r : ℕ, 2 ≤ r →
    (1 : ℝ) / (16 * t ^ 2) ≤ smoothedTuran r t := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (window_eventually 0 le_rfl)
  refine ⟨max 4 t₀, le_max_left .., fun t ht r hr => ?_⟩
  obtain ⟨ht4, hl, hw, _⟩ := ht₀ t ((le_max_right ..).trans ht)
  exact lower_at ht4 hl hw hr

private theorem deltaErr_width {t : ℝ} (ht : 0 < t) (hl : 0 ≤ log t) :
    width t * log t / t = 20 * deltaErr t := by
  have hs := sq_sqrt ht.le
  rw [width, sqrt_mul ht.le, deltaErr,
    show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add' hl (by norm_num),
    rpow_one, ← sqrt_eq_rpow]
  field_simp [ht.ne', (sqrt_pos.2 ht).ne']
  rw [hs]
  ring

private theorem abs_tsum_sub_le {f g b : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hb : Summable b) (h : ∀ j, |f j - g j| ≤ b j) :
    |(∑' j, f j) - ∑' j, g j| ≤ ∑' j, b j := by
  rw [← hf.tsum_sub hg, ← Real.norm_eq_abs]
  have hs : Summable (fun j => ‖f j - g j‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using h)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (by simpa only [Real.norm_eq_abs] using h) hb)

private theorem tail_to_relative {t U : ℝ} (ht : 4 ≤ t) (hU : 1 / (16 * t ^ 2) ≤ U) :
    2 / t ^ 10 ≤ (32 / t) * U := by
  have ht0 : 0 < t := by linarith
  calc
    2 / t ^ 10 ≤ 2 / t ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by linarith) (by decide))
    _ = (32 / t) * (1 / (16 * t ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (by positivity)

private theorem log_ratio_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) / a ≤ log (a / b) ∧ log (a / b) ≤ (a - b) / b := by
  constructor
  · convert one_sub_inv_le_log_of_pos (div_pos ha hb) using 1
    field_simp
  · convert log_le_sub_one_of_pos (div_pos ha hb) using 1
    field_simp

private theorem abs_mul_div_le {t a x y W : ℝ} (ht : 0 < t) (ha : t / 2 ≤ a)
    (hx : |x| ≤ 2 * W) :
    |x * y / a| ≤ 4 * W * |y| / t := by
  have ha0 : 0 < a := by linarith
  rw [abs_div, abs_of_pos ha0, abs_mul]
  calc
    _ ≤ (2 * W) * |y| / a := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) ha0.le
    _ ≤ (2 * W) * |y| / (t / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg ((abs_nonneg _).trans hx) (abs_nonneg _)) (by linarith) ha
    _ = _ := by ring

private theorem poisson_log {v : ℝ} (hv : 0 < v) (j : ℕ) :
    log (poissonWeight v j) = -v + (j : ℝ) * log v - log (j.factorial : ℝ) := by
  rw [poissonWeight, log_div (by positivity) (by positivity), log_mul (exp_ne_zero _) (by positivity),
    log_exp, log_pow]

private theorem rate_log_bound {t v W : ℝ} {j : ℕ} (ht : 0 < t)
    (hv : t / 2 ≤ v) (hj : |(j : ℝ) - t| ≤ 2 * W) (hjv : |(j : ℝ) - v| ≤ 2 * W) :
    |log (poissonWeight v j) - log (poissonWeight t j)| ≤ 4 * W * |v - t| / t := by
  have hv0 : 0 < v := by linarith
  have he : log (poissonWeight v j) - log (poissonWeight t j) =
      t - v + (j : ℝ) * log (v / t) := by
    rw [poisson_log hv0, poisson_log ht, log_div hv0.ne' ht.ne']
    ring
  have ⟨hl, hu⟩ := log_ratio_bounds hv0 ht
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hlow : ((j : ℝ) - v) * (v - t) / v ≤ t - v + (j : ℝ) * log (v / t) := by
    have h := mul_le_mul_of_nonneg_left hl hj0
    have e : ((j : ℝ) - v) * (v - t) / v = t - v + j * ((v - t) / v) := by
      field_simp
      ring
    rw [e]
    linarith only [h]
  have hhigh : t - v + (j : ℝ) * log (v / t) ≤ ((j : ℝ) - t) * (v - t) / t := by
    have h := mul_le_mul_of_nonneg_left hu hj0
    have e : ((j : ℝ) - t) * (v - t) / t = t - v + j * ((v - t) / t) := by
      field_simp
      ring
    rw [e]
    linarith only [h]
  rw [he, abs_le]
  exact ⟨(abs_le.mp (abs_mul_div_le ht hv hjv (y := v - t))).1.trans hlow,
    hhigh.trans (le_abs_self _ |>.trans (abs_mul_div_le ht (by linarith) hj))⟩

private theorem log_step {v : ℝ} (hv : 0 < v) (k : ℕ) :
    log (poissonWeight v (k + 1)) - log (poissonWeight v k) = log (v / (k + 1)) := by
  rw [poisson_log hv, poisson_log hv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    log_mul (by positivity) (by positivity), log_div hv.ne' (by positivity)]
  ring

private theorem shift_log_bound {t v W : ℝ} {j h : ℕ} (ht : 0 < t)
    (hv : t / 2 ≤ v) (hh : h ≤ j) (hj : t / 2 ≤ (j : ℝ) - h)
    (hW : |v - (j : ℝ)| + h ≤ 2 * W) :
    |log (poissonWeight v (j - h)) - log (poissonWeight v j)| ≤ 4 * W * h / t := by
  have hv0 : 0 < v := by linarith
  let f (i : ℕ) := log (poissonWeight v (j - h + i))
  have he := Finset.sum_range_sub (fun i => f i) h
  change (∑ i ∈ range h, (f (i + 1) - f i)) = f h - f 0 at he
  have h₀ : f 0 = log (poissonWeight v (j - h)) := by simp [f]
  have h₁ : f h = log (poissonWeight v j) := by simp [f, Nat.sub_add_cancel hh]
  rw [← h₀, ← h₁, abs_sub_comm, ← he]
  calc
    _ ≤ ∑ i ∈ range h, |f (i + 1) - f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ range h, 4 * W / t := by
      apply sum_le_sum
      intro i hi
      let k := j - h + i
      have hkj : k + 1 ≤ j := by dsimp [k]; have := mem_range.1 hi; omega
      have hk0 : t / 2 ≤ (k : ℝ) + 1 := by
        have hh' : (j : ℝ) - h = ((j - h : ℕ) : ℝ) := (Nat.cast_sub hh).symm
        have hk' : (j - h : ℕ) ≤ k := Nat.le_add_right ..
        have : ((j - h : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
        linarith
      have hk : |v - ((k : ℝ) + 1)| ≤ 2 * W := by
        have hk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
        have hb : (j : ℝ) - h ≤ (k : ℝ) := by simp [k, Nat.cast_add, Nat.cast_sub hh]
        apply (abs_sub_le v (j : ℝ) ((k : ℝ) + 1)).trans
        rw [abs_of_nonneg (sub_nonneg.2 hk')]
        linarith
      have ⟨hl, hu⟩ := log_ratio_bounds hv0 (show 0 < (k : ℝ) + 1 by positivity)
      change |log (poissonWeight v (k + 1)) - log (poissonWeight v k)| ≤ _
      rw [log_step hv0, abs_le]
      have hb (a : ℝ) (ha : t / 2 ≤ a) : |(v - ((k : ℝ) + 1)) / a| ≤ 4 * W / t := by
        simpa using abs_mul_div_le ht ha hk (y := 1)
      exact ⟨(abs_le.mp (hb v hv)).1.trans hl, hu.trans
        ((le_abs_self _).trans (hb _ hk0))⟩
    _ = _ := by simp; ring

private def shiftedWeight (v : ℝ) (h j : ℕ) : ℝ :=
  if h ≤ j then poissonWeight v (j - h) else 0

private theorem shifted_sum {a : ℕ → ℝ} {v : ℝ} {h : ℕ}
    (ha : Summable (fun j : ℕ => a (j + h) * poissonWeight v j)) :
    Summable (fun j => a j * shiftedWeight v h j) ∧
      (∑' j, a j * shiftedWeight v h j) = ∑' j, a (j + h) * poissonWeight v j := by
  have he (j : ℕ) : shiftedWeight v h (j + h) = poissonWeight v j := by
    simp [shiftedWeight]
  have hs : Summable (fun j => a j * shiftedWeight v h j) :=
    (summable_nat_add_iff h).1 (by simpa only [he] using ha)
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add h]
  rw [sum_eq_zero (fun j hj => by simp [shiftedWeight, not_le.2 (mem_range.1 hj)]), zero_add]
  exact tsum_congr fun j => by rw [he]

private theorem central_weight_bound {t v C_v C_h : ℝ} {h j : ℕ}
    (ht : 4 ≤ t) (hl : 1 ≤ log t) (hw : width t ≤ t / 4)
    (hv : |v - t| ≤ C_v * log t) (hh : (h : ℝ) ≤ C_h * log t)
    (hc : |v - t| + h ≤ width t / 20) (hj : |(j : ℝ) - t| ≤ width t)
    (hs : 80 * (C_v + C_h) * deltaErr t ≤ 1) :
    |shiftedWeight v h j - poissonWeight t j| ≤
      (160 * (C_v + C_h) * deltaErr t) * poissonWeight t j := by
  have ht0 : 0 < t := by linarith
  have hw0 : 0 ≤ width t := by unfold width; positivity
  have hv0 : t / 2 ≤ v := by linarith [neg_abs_le (v - t), Nat.cast_nonneg (α := ℝ) h]
  have hj0 : t / 2 ≤ (j : ℝ) - h := by linarith [neg_abs_le ((j : ℝ) - t), abs_nonneg (v - t)]
  have hhj : h ≤ j := by exact_mod_cast (show (h : ℝ) ≤ j by linarith)
  have hc' : |v - (j : ℝ)| + h ≤ 2 * width t := by
    linarith [(abs_sub_le v t (j : ℝ)), show |t - (j : ℝ)| ≤ width t by rwa [abs_sub_comm]]
  have hjv : |(j : ℝ) - v| ≤ 2 * width t := by
    rw [abs_sub_comm]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  let x := log (poissonWeight v (j - h)) - log (poissonWeight t j)
  have hx : |x| ≤ 80 * (C_v + C_h) * deltaErr t := calc
    _ ≤ _ := abs_sub_le _ (log (poissonWeight v j)) _
    _ ≤ _ := add_le_add (shift_log_bound ht0 hv0 hhj hj0 hc')
      (rate_log_bound ht0 hv0 (hj.trans (by linarith)) hjv)
    _ ≤ 4 * (C_v + C_h) * (width t * log t / t) := by
      rw [← mul_div_assoc (4 * (C_v + C_h)), ← add_div]
      apply div_le_div_of_nonneg_right _ ht0.le
      calc
        _ = 4 * width t * (|v - t| + h) := by ring
        _ ≤ 4 * width t * (C_v * log t + C_h * log t) :=
          mul_le_mul_of_nonneg_left (add_le_add hv hh) (by positivity)
        _ = _ := by ring
    _ = _ := by rw [deltaErr_width ht0 (by linarith)]; ring
  have hp := poisson_pos ht0 j
  have hvp := poisson_pos (show 0 < v by linarith) (j - h)
  have he : poissonWeight v (j - h) = exp x * poissonWeight t j := by
    dsimp [x]
    rw [exp_sub, exp_log hvp, exp_log hp, div_mul_cancel₀ _ hp.ne']
  rw [shiftedWeight, if_pos hhj, he, ← sub_one_mul, abs_mul, abs_of_pos hp]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have h := abs_exp_sub_one_le (hx.trans hs)
  linarith only [h, hx]

theorem smoothedTuranShift_approx (C_v C_h : ℝ) (hCv : 0 ≤ C_v) (hCh : 0 ≤ C_h) :
    ∃ C t₀ : ℝ, 0 < C ∧ 4 ≤ t₀ ∧
      ∀ t ≥ t₀, ∀ v : ℝ, |v - t| ≤ C_v * log t →
        ∀ h : ℕ, (h : ℝ) ≤ C_h * log t →
          ∀ r : ℕ, 2 ≤ r →
            |smoothedTuranShift r h v - smoothedTuran r t| ≤
              C * deltaErr t * smoothedTuran r t := by
  let A := C_v + C_h
  have hA : 0 ≤ A := add_nonneg hCv hCh
  have hsmall : ∀ᶠ t in atTop, 80 * A * deltaErr t ≤ 1 := by
    have ht := deltaErr_tendsto_zero.const_mul (80 * A)
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)) |>.mono fun _ h => le_of_lt h
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((window_eventually A hA).and hsmall)
  refine ⟨160 * A + 64, max 4 t₀, by positivity, le_max_left .., ?_⟩
  intro t ht v hv h hh r hr
  obtain ⟨⟨ht4, hl, hw, hA'⟩, hs⟩ := ht₀ t ((le_max_right ..).trans ht)
  have ht0 : 0 < t := by linarith
  have hc : |v - t| + h ≤ width t / 20 := (add_le_add hv hh).trans (by simpa [A, add_mul] using hA')
  have hv0 : 0 ≤ v := by linarith [neg_abs_le (v - t), Nat.cast_nonneg (α := ℝ) h]
  let P (j : ℕ) := width t < |(j : ℝ) - t|
  let a := turanLim r
  let q := shiftedWeight v h
  let p := poissonWeight t
  let d := 160 * A * deltaErr t
  have hd : 0 ≤ d := by unfold d deltaErr; positivity
  have hq0 (j : ℕ) : 0 ≤ q j := by unfold q shiftedWeight; split <;> simp [poisson_nonneg hv0]
  have hp0 (j : ℕ) : 0 ≤ p j := poisson_nonneg ht0.le j
  have ha0 := turanLim_nonneg r
  have ha1 := turanLim_le_one r
  have ⟨hq, hqe⟩ := shifted_sum (h := h)
    (weighted_summable hv0 (fun j => ha0 (j + h)) (fun j => ha1 (j + h)))
  have hp := weighted_summable ht0.le ha0 ha1
  have hpeq : smoothedTuran r t = ∑' j, a j * p j := by
    rw [← smoothed_zero, smoothed_eq]
    rfl
  have hqeq : smoothedTuranShift r h v = ∑' j, a j * q j := by
    rw [smoothed_eq]
    exact hqe.symm
  have htq := sum_cut (poisson_sum v).summable (fun j => P (j + h)) (poisson_nonneg hv0)
  have ⟨hqs, hqt⟩ := shifted_sum (v := v) (h := h) (a := fun j => if P j then 1 else 0)
    (by simpa only [ite_mul, one_mul, zero_mul] using htq)
  simp only [ite_mul, one_mul, zero_mul] at hqs hqt
  change (∑' j, if P j then q j else 0) = _ at hqt
  have hpt : (∑' j, if P j then p j else 0) ≤ 2 / t ^ 10 := by
    simpa only [Nat.add_zero] using poisson_window_tail (v := t) (h := 0) ht4 hl hw
      (by simp [width])
  have hs' := (hp.mul_left d).add (hqs.add (sum_cut (poisson_sum t).summable P hp0))
  have hb : ∀ j, |a j * q j - a j * p j| ≤
      d * (a j * p j) + ((if P j then q j else 0) + (if P j then p j else 0)) := by
    intro j
    rw [← mul_sub, abs_mul, abs_of_nonneg (ha0 j)]
    by_cases hj : P j
    · simp only [hj, if_true]
      have h : |q j - p j| ≤ q j + p j := by
        simpa only [abs_of_nonneg (hq0 j), abs_of_nonneg (hp0 j)] using abs_sub (q j) (p j)
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha1 j)).trans
        (h.trans (le_add_of_nonneg_left (mul_nonneg hd (mul_nonneg (ha0 j) (hp0 j)))))
    · simp only [hj, if_false, add_zero]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (central_weight_bound ht4 hl hw hv hh hc (le_of_not_gt hj) hs) (ha0 j)
  rw [hqeq, hpeq]
  refine (abs_tsum_sub_le hq hp hs' hb).trans ?_
  rw [Summable.tsum_add (hp.mul_left d) (hqs.add (sum_cut (poisson_sum t).summable P hp0)),
    tsum_mul_left, Summable.tsum_add hqs (sum_cut (poisson_sum t).summable P hp0),
    ← hpeq, hqt, add_mul, add_mul]
  have htail := tail_to_relative ht4 (lower_at ht4 hl hw hr)
  have he : 2 / t ^ 10 ≤ 32 * deltaErr t * smoothedTuran r t := by
    rw [show 32 / t = 32 * (1 / t) by ring] at htail
    exact htail.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_div_le_deltaErr (by linarith) hl) (by norm_num))
      (smoothedTuran_nonneg r ht0.le))
  have hqtail := poisson_window_tail ht4 hl hw hc
  change (∑' j, if P (j + h) then poissonWeight v j else 0) ≤ _ at hqtail
  dsimp only [d]
  linarith only [hpt, hqtail, he]

private theorem entire_summable (r : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun j : ℕ => (cCoeff r j : ℝ) * z ^ j / (j.factorial : ℝ)) := by
  apply (summable_pow_div_factorial z).of_nonneg_of_le
  · intro j
    exact div_nonneg (mul_nonneg (cCoeff_nonneg r j) (pow_nonneg hz j)) (Nat.cast_nonneg _)
  · intro j
    rw [mul_div_assoc]
    exact mul_le_of_le_one_left (by positivity) (cCoeff_le_one r j)

theorem entireF_pos (r : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < entireF r z := by
  refine zero_lt_one.trans_le ?_
  unfold entireF
  convert (entire_summable r hz).le_tsum 0 (fun j _ =>
    div_nonneg (mul_nonneg (cCoeff_nonneg r j) (pow_nonneg hz j)) (Nat.cast_nonneg _)) using 1
  simp [cCoeff]

private theorem coeff_diff {r j : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) :
    (cCoeff r j : ℝ) - turanLim r j ≤ (2 / (j : ℝ)) * turanLim r j := by
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith
  have hc : (Nat.choose j 2 : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow j 2
  have hh : (Nat.choose j 2 : ℝ) / (j : ℝ) ^ 3 ≤ 1 / j := by
    apply (div_le_iff₀ (by positivity)).2
    simpa [div_eq_mul_inv, pow_succ, show (j : ℝ) ≠ 0 from hj0.ne', mul_assoc, mul_comm, mul_left_comm] using hc
  have hh' : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hj2
  have h := cCoeff_mul_le_turanLim hr hj
  have he := mul_le_mul_of_nonneg_left
    (show 1 - 1 / (j : ℝ) ≤ 1 - (Nat.choose j 2 : ℝ) / (j : ℝ) ^ 3 by linarith) (cCoeff_nonneg r j)
  have hbound : (cCoeff r j : ℝ) ≤ 2 * turanLim r j := by
    linarith only [h, he, mul_le_mul_of_nonneg_left hh' (cCoeff_nonneg r j)]
  have hle := mul_le_mul_of_nonneg_right hbound (show 0 ≤ 1 / (j : ℝ) by positivity)
  linarith only [h, he, hle,
    show 2 * turanLim r j * (1 / (j : ℝ)) = (2 / (j : ℝ)) * turanLim r j by ring]

theorem exp_neg_mul_entireF_approx :
    ∃ C t₀ : ℝ, 0 < C ∧ 4 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ r : ℕ, 2 ≤ r →
      |exp (-t) * entireF r t - smoothedTuran r t| ≤ (C / t) * smoothedTuran r t := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (window_eventually 0 le_rfl)
  refine ⟨36, max 4 t₀, by norm_num, le_max_left .., fun t ht r hr => ?_⟩
  obtain ⟨ht4, hl, hw, _⟩ := ht₀ t ((le_max_right ..).trans ht)
  have ht0 : 0 < t := by linarith
  let P (j : ℕ) := width t < |(j : ℝ) - t|
  let p := poissonWeight t
  let a := turanLim r
  let c (j : ℕ) := (cCoeff r j : ℝ)
  have hp0 (j : ℕ) : 0 ≤ p j := poisson_nonneg ht0.le j
  have ha := weighted_summable ht0.le (turanLim_nonneg r) (turanLim_le_one r)
  have hc := weighted_summable ht0.le (cCoeff_nonneg r) (cCoeff_le_one r)
  have hcut := sum_cut (poisson_sum t).summable P hp0
  have hpeq : smoothedTuran r t = ∑' j, a j * p j := by rw [← smoothed_zero, smoothed_eq]; rfl
  have hceq : exp (-t) * entireF r t = ∑' j, c j * p j := by
    rw [entireF, ← tsum_mul_left]
    exact tsum_congr fun j => by unfold c p poissonWeight; ring
  rw [hceq, hpeq]
  refine (abs_tsum_sub_le hc ha ((ha.mul_left (4 / t)).add hcut) ?_).trans ?_
  · intro j
    rw [← sub_mul, abs_mul, abs_of_nonneg (hp0 j),
      abs_of_nonneg (sub_nonneg.2 (turanLim_le_cCoeff hr j))]
    by_cases hj : P j
    · simp only [hj, if_true]
      have h : c j - a j ≤ 1 := by
        linarith [(cCoeff_le_one r j), turanLim_nonneg r j]
      exact (mul_le_of_le_one_left (hp0 j) h).trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (mul_nonneg (turanLim_nonneg r j) (hp0 j))))
    · simp only [hj, if_false, add_zero]
      have hj' := (abs_le.mp (le_of_not_gt hj)).1
      change -width t ≤ (j : ℝ) - t at hj'
      have hj2 : 2 ≤ j := by exact_mod_cast (show (2 : ℝ) ≤ j by linarith)
      have hd : 2 / (j : ℝ) ≤ 4 / t := by
        calc
          _ ≤ 2 / (t / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right ((coeff_diff hr hj2).trans
        (mul_le_mul_of_nonneg_right hd (turanLim_nonneg r j))) (hp0 j)).trans_eq (mul_assoc ..)
  · rw [Summable.tsum_add (ha.mul_left _) hcut, tsum_mul_left, ← hpeq]
    have htail : (∑' j, if P j then p j else 0) ≤ 2 / t ^ 10 := by
      simpa only [Nat.add_zero] using poisson_window_tail (v := t) (h := 0) ht4 hl hw
        (by simp [width])
    have h := htail.trans (tail_to_relative ht4 (lower_at ht4 hl hw hr))
    linarith only [h, show (36 / t) * smoothedTuran r t =
      (4 / t) * smoothedTuran r t + (32 / t) * smoothedTuran r t by ring]

end
end Erdos538
