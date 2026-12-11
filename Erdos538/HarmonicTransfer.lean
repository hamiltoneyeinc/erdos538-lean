import Erdos538.Defs
import Erdos538.Mertens
import Erdos538.SimplexTuran

namespace Erdos538

open Finset Filter Real
noncomputable section

noncomputable def smoothedTuran (r : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑' j : ℕ, turanLim r j * t ^ j / (Nat.factorial j : ℝ)

noncomputable def smoothedTuranShift (r h : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑' j : ℕ, turanLim r (j + h) * t ^ j / (Nat.factorial j : ℝ)

theorem summable_turanLim_poisson (r h : ℕ) (t : ℝ) :
    Summable (fun j : ℕ => turanLim r (j + h) * t ^ j / (Nat.factorial j : ℝ)) := by
  refine (Real.summable_pow_div_factorial |t|).of_norm_bounded fun j => ?_
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (turanLim_nonneg r (j + h)),
    abs_of_nonneg (Nat.cast_nonneg j.factorial : (0 : ℝ) ≤ _), mul_div_assoc]
  exact mul_le_of_le_one_left (by positivity) (turanLim_le_one ..)

theorem smoothedTuranShift_nonneg (r h : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ smoothedTuranShift r h t := by
  exact mul_nonneg (exp_nonneg _) (tsum_nonneg fun j =>
    div_nonneg (mul_nonneg (turanLim_nonneg ..) (pow_nonneg ht _)) (Nat.cast_nonneg _))

theorem smoothedTuranShift_le_one (r h : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    smoothedTuranShift r h t ≤ 1 := by
  have hs := (summable_turanLim_poisson r h t).tsum_le_tsum (g := fun j : ℕ =>
    t ^ j / (j.factorial : ℝ)) (fun j => by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_left (by positivity) (turanLim_le_one ..))
    (Real.summable_pow_div_factorial t)
  rw [(NormedSpace.expSeries_div_hasSum_exp t).tsum_eq, ← Real.exp_eq_exp_ℝ] at hs
  simpa only [smoothedTuranShift, ← exp_add, neg_add_cancel, exp_zero] using
    mul_le_mul_of_nonneg_left hs (exp_nonneg (-t))

theorem smoothedTuran_nonneg (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ smoothedTuran r t := smoothedTuranShift_nonneg r 0 ht

theorem smoothedTuran_le_one (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    smoothedTuran r t ≤ 1 := smoothedTuranShift_le_one r 0 ht

/-! ### Finite exponent boxes -/

private abbrev recip (n : ℕ) : ℝ := 1 / (n : ℝ)

def coprimeSet (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun w => ∀ p ∈ S, ¬ p ∣ w)

private abbrev Box (S : Finset ℕ) (N : ℕ) := S → Fin (N + 1)

private def boxVal {S : Finset ℕ} {N : ℕ} (e : Box S N) : ℕ :=
  ∏ p : S, (p : ℕ) ^ (e p : ℕ)

private def boxWeight {S : Finset ℕ} {N : ℕ} (e : Box S N) : ℝ :=
  ∏ p : S, recip p ^ (e p : ℕ)

private def geom (M : ℕ) (x : ℝ) : ℝ := ∑ a : Fin (M + 1), x ^ (a : ℕ)

private def boxZ (S : Finset ℕ) (N : ℕ) : ℝ := ∏ p : S, geom N (recip p)

private def residueMass (S : Finset ℕ) (N : ℕ) : ℝ := ∑ w ∈ coprimeSet S N, recip w

private def boxPairs (S : Finset ℕ) (N : ℕ) : Finset (ℕ × Box S N) :=
  coprimeSet S N ×ˢ univ

private def pairVal {S : Finset ℕ} {N : ℕ} (a : ℕ × Box S N) : ℕ := a.1 * boxVal a.2

private theorem boxVal_pos {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : Box S N) : 0 < boxVal e :=
  prod_pos fun p _ => pow_pos (hS p p.property).pos _

private theorem boxWeight_eq {S : Finset ℕ} {N : ℕ} (e : Box S N) :
    boxWeight e = recip (boxVal e) := by
  simp only [boxWeight, boxVal, Nat.cast_prod, Nat.cast_pow, one_div, inv_pow, prod_inv_distrib]

private theorem boxFactor {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : Box S N) (p : ℕ) :
    (boxVal e).factorization p = if hp : p ∈ S then (e ⟨p, hp⟩ : ℕ) else 0 := by
  classical
  unfold boxVal
  rw [Nat.factorization_prod_apply (S := (univ : Finset S))
    (fun q _ => pow_ne_zero _ (hS q q.property).ne_zero)]
  have hother (q : S) (h : (q : ℕ) ≠ p) : ((q : ℕ) ^ (e q : ℕ)).factorization p = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply,
      (hS q q.property).factorization, Finsupp.single_eq_of_ne h.symm, smul_zero]
  split_ifs with hp
  · rw [sum_eq_single (⟨p, hp⟩ : S) (fun q _ hq =>
      hother q (fun h => hq (Subtype.ext h))) (by simp), Nat.factorization_pow_self (hS p hp)]
  · exact sum_eq_zero fun q _ => hother q (fun h => hp (h ▸ q.property))

private theorem pairVal_pos {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {a : ℕ × Box S N} (ha : a ∈ boxPairs S N) : 0 < pairVal a :=
  Nat.mul_pos (mem_Icc.1 (mem_filter.1 (mem_product.1 ha).1).1).1 (boxVal_pos hS _)

private theorem pairVal_inj {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn (@pairVal S N) (boxPairs S N : Set (ℕ × Box S N)) := by
  classical
  rintro ⟨w, e⟩ ha ⟨u, f⟩ hb heq
  have hw := mem_filter.1 (mem_product.1 ha).1
  have hu := mem_filter.1 (mem_product.1 hb).1
  have hw' : w ≠ 0 := Nat.ne_of_gt (mem_Icc.1 hw.1).1
  have hu' : u ≠ 0 := Nat.ne_of_gt (mem_Icc.1 hu.1).1
  change w * boxVal e = u * boxVal f at heq
  have hef : e = f := by
    funext p
    apply Fin.ext
    have h := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [Nat.factorization_mul hw' (boxVal_pos hS e).ne',
      Nat.factorization_mul hu' (boxVal_pos hS f).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hw.2 p p.property),
      Nat.factorization_eq_zero_of_not_dvd (hu.2 p p.property), zero_add,
      boxFactor hS, dif_pos p.property] at h
    exact h
  subst f
  rw [Nat.mul_right_cancel (boxVal_pos hS e) heq]

private theorem pairVal_surj {S : Finset ℕ} {N n : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hn : n ∈ Icc 1 N) : ∃ a ∈ boxPairs S N, pairVal a = n := by
  classical
  have hn' := mem_Icc.1 hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn'.1
  let e : Box S N := fun p => ⟨n.factorization p, Nat.lt_succ_of_le <|
    Nat.factorization_le_of_le_pow (hn'.2.trans ((Nat.lt_two_pow_self (n := N)).le.trans
      (Nat.pow_le_pow_left (hS p p.property).two_le _)))⟩
  have hd0 := (boxVal_pos hS e).ne'
  have hd : boxVal e ∣ n := (Nat.factorization_le_iff_dvd hd0 hn0).1 <| by
    intro p
    rw [boxFactor hS]
    split_ifs <;> simp [e]
  obtain ⟨w, hw⟩ := hd
  rw [mul_comm] at hw
  have hw0 : w ≠ 0 := by
    intro h
    exact hn0 (by simp [hw, h])
  have hwN : w ≤ N := (Nat.le_mul_of_pos_right w (boxVal_pos hS e)).trans (hw ▸ hn'.2)
  refine ⟨(w, e), mem_product.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero hw0, hwN⟩, ?_⟩,
    mem_univ _⟩, hw.symm⟩
  intro p hp hpd
  have hf := congrArg (fun n : ℕ => n.factorization p) hw
  simp only [Nat.factorization_mul hw0 hd0, Finsupp.add_apply, boxFactor hS, dif_pos hp, e] at hf
  have hp0 : w.factorization p ≠ 0 := by
    simp [Nat.factorization_eq_zero_iff, hw0, (hS p hp), hpd]
  omega

private theorem pair_mass {S : Finset ℕ} {N : ℕ} (a : ℕ × Box S N) :
    recip (pairVal a) = recip a.1 * boxWeight a.2 := by
  simp [pairVal, boxWeight_eq, Nat.cast_mul, one_div, mul_inv_rev, mul_comm]

private theorem boxZ_eq_sum (S : Finset ℕ) (N : ℕ) : boxZ S N = ∑ e : Box S N, boxWeight e :=
  Fintype.prod_sum _

private theorem sum_pair_mass (S : Finset ℕ) (N : ℕ) :
    ∑ a ∈ boxPairs S N, recip (pairVal a) = residueMass S N * boxZ S N := by
  simp only [boxPairs, sum_product, pair_mass, ← mul_sum, ← boxZ_eq_sum, sum_mul, residueMass]

private theorem sum_box_filter_eq {S : Finset ℕ} {N : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (g : ℕ → ℝ) :
    ∑ a ∈ (boxPairs S N).filter (fun a => pairVal a ∈ A), g (pairVal a) = ∑ n ∈ A, g n := by
  classical
  refine sum_bij (fun a _ => pairVal a) (fun a ha => (mem_filter.1 ha).2)
    (fun a ha b hb => pairVal_inj hS (mem_filter.1 ha).1 (mem_filter.1 hb).1) ?_ (by simp)
  intro n hn
  obtain ⟨a, ha, he⟩ := pairVal_surj hS (hA hn)
  exact ⟨a, mem_filter.2 ⟨ha, he ▸ hn⟩, he⟩

private theorem geom_succ (M : ℕ) (x : ℝ) :
    geom (M + 1) x = 1 + x * geom M x := by
  rw [geom, Fin.sum_univ_succ, geom, mul_sum]
  simp [pow_succ']

private theorem geom_nonneg (M : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ geom M x :=
  sum_nonneg fun _ _ => by positivity

private theorem geom_mono (M : ℕ) {x : ℝ} (hx : 0 ≤ x) : geom M x ≤ geom (M + 1) x := by
  unfold geom
  rw [Fin.sum_univ_castSucc (fun a : Fin (M + 1 + 1) => x ^ (a : ℕ))]
  simp only [Fin.val_castSucc]
  exact le_add_of_nonneg_right (pow_nonneg hx _)

private theorem geom_ge_one (M : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ geom M x := by
  cases M with
  | zero => simp [geom]
  | succ M =>
    rw [geom_succ]
    exact le_add_of_nonneg_right (mul_nonneg hx (geom_nonneg M hx))

private def geomMoment (M : ℕ) (x : ℝ) : ℝ :=
  ∑ a : Fin (M + 1), (a : ℝ) * x ^ (a : ℕ)

private theorem geomMoment_succ (M : ℕ) (x : ℝ) :
    geomMoment (M + 1) x = x * (geomMoment M x + geom M x) := by
  rw [geomMoment, Fin.sum_univ_succ, geomMoment, geom, ← sum_add_distrib, mul_sum]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem geomMoment_le (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 - x) * geomMoment M x ≤ x * geom M x := by
  induction M with
  | zero => simp [geomMoment, geom, hx]
  | succ M ih =>
    rw [geomMoment_succ, show (1 - x) * (x * (geomMoment M x + geom M x)) =
      x * ((1 - x) * geomMoment M x + (1 - x) * geom M x) by ring]
    calc
      _ ≤ x * (x * geom M x + (1 - x) * geom M x) :=
        mul_le_mul_of_nonneg_left (add_le_add_left ih _) hx
      _ = x * geom M x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom_mono M hx) hx

private theorem geom_tail_le (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ a : Fin (M + 1), if 2 ≤ (a : ℕ) then x ^ (a : ℕ) else 0) ≤ x ^ 2 * geom M x := by
  cases M with
  | zero => simpa [geom] using pow_nonneg hx 2
  | succ M =>
    cases M with
    | zero =>
      simp [Fin.sum_univ_two, geom]
      positivity
    | succ M =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.reduceLeDiff, ↓reduceIte, zero_add,
        show ∀ k : ℕ, 2 ≤ k + 1 + 1 by omega, pow_succ]
      calc
        _ = x ^ 2 * geom M x := by
          rw [geom, mul_sum]
          exact sum_congr rfl (fun a _ => by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left ((geom_mono M hx).trans (geom_mono (M + 1) hx)) (by positivity)

private theorem geom_inv_bound (M : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    geom M x ≤ (1 - x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr h1)]
  induction M with
  | zero => simp [geom, hx]
  | succ M ih =>
    rw [geom_succ]
    have h := mul_le_mul_of_nonneg_left ih hx
    nlinarith only [h]

private theorem coordinate_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (f : ι → ℝ) (b : ℝ) :
    (∏ q : ι, if q = p then b else f q) = b * ∏ q ∈ univ.erase p, f q := by
  simpa only [Function.update_apply, sdiff_singleton_eq_erase] using
    prod_update_of_mem (mem_univ p) f b

private theorem box_coordinate_sum {S : Finset ℕ} {N : ℕ} (p : S) (g : Fin (N + 1) → ℝ) :
    (∑ e : Box S N, g (e p) * ∏ q ∈ univ.erase p, recip q ^ (e q : ℕ)) =
      (∑ a, g a) * ∏ q ∈ univ.erase p, geom N (recip q) := by
  classical
  have h := Fintype.prod_sum (fun (q : S) (a : Fin (N + 1)) =>
    if q = p then g a else recip q ^ (a : ℕ))
  have hright (e : Box S N) (q : S) :
      (if q = p then g (e q) else recip q ^ (e q : ℕ)) =
        if q = p then g (e p) else recip q ^ (e q : ℕ) := by
    split_ifs with hq
    · rw [hq]
    · rfl
  have hleft (q : S) : (∑ a : Fin (N + 1), if q = p then g a else recip q ^ (a : ℕ)) =
      if q = p then ∑ a, g a else geom N (recip q) := by
    by_cases hq : q = p <;> simp only [hq, if_true, if_false, geom]
  simp_rw [hleft, hright, coordinate_prod] at h
  exact h.symm

private theorem boxWeight_coordinate {S : Finset ℕ} {N : ℕ} (e : Box S N) (p : S) :
    boxWeight e = (recip p ^ (e p : ℕ)) * ∏ q ∈ univ.erase p, recip q ^ (e q : ℕ) := by
  rw [mul_comm]
  exact (prod_erase_mul _ _ (mem_univ p)).symm

private theorem boxZ_coordinate {S : Finset ℕ} (N : ℕ) (p : S) :
    boxZ S N = geom N (recip p) * ∏ q ∈ univ.erase p, geom N (recip q) := by
  rw [mul_comm]
  exact (prod_erase_mul _ _ (mem_univ p)).symm

private theorem box_log_moment {S : Finset ℕ} (N : ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ e : Box S N, boxWeight e * log (boxVal e : ℝ)) ≤
      boxZ S N * ∑ p ∈ S, log (p : ℝ) / ((p : ℝ) - 1) := by
  classical
  have hlog (e : Box S N) : log (boxVal e : ℝ) =
      ∑ p : S, (e p : ℝ) * log (p : ℝ) := by
    simp only [boxVal, Nat.cast_prod, Nat.cast_pow]
    rw [log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast (hS p p.property).ne_zero))]
    simp [log_pow]
  simp_rw [hlog, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_subtype S (fun _ => Iff.rfl)]
  refine sum_le_sum fun p _ => ?_
  have hp : (1 : ℝ) < p := by exact_mod_cast (hS p p.property).one_lt
  have hx : 0 ≤ recip p := by positivity
  have hab (e : Box S N) : boxWeight e * (e p : ℝ) =
      ((e p : ℝ) * recip p ^ (e p : ℕ)) * ∏ q ∈ univ.erase p, recip q ^ (e q : ℕ) := by
    rw [boxWeight_coordinate e p]
    ring
  simp_rw [hab]
  rw [box_coordinate_sum p (fun a => (a : ℝ) * recip p ^ (a : ℕ)), boxZ_coordinate N p]
  have hm : geomMoment N (recip p) ≤ geom N (recip p) / ((p : ℝ) - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hp)).2
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    convert mul_le_mul_of_nonneg_right (geomMoment_le N hx) (Nat.cast_nonneg (p : ℕ))
      using 1 <;> field_simp
  calc
    _ ≤ (geom N (recip p) / ((p : ℝ) - 1) * ∏ q ∈ univ.erase p, geom N (recip q)) *
        log (p : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
        (prod_nonneg fun _ _ => geom_nonneg _ (by positivity))) (log_nonneg hp.le)
    _ = _ := by ring

private def boxRepeats {S : Finset ℕ} {N : ℕ} (e : Box S N) : Prop :=
  ∃ p : S, 2 ≤ (e p : ℕ)

private instance {S : Finset ℕ} {N : ℕ} (e : Box S N) : Decidable (boxRepeats e) :=
  inferInstanceAs (Decidable (∃ p : S, 2 ≤ (e p : ℕ)))

private theorem box_repeat_le {S : Finset ℕ} (N : ℕ) :
    (∑ e ∈ (univ : Finset (Box S N)).filter boxRepeats, boxWeight e) ≤
      boxZ S N * ∑ p ∈ S, recip p ^ 2 := by
  classical
  rw [sum_filter]
  calc
    _ ≤ ∑ e : Box S N, ∑ p : S, if 2 ≤ (e p : ℕ) then boxWeight e else 0 := by
      refine sum_le_sum fun e _ => ?_
      split_ifs with h
      · obtain ⟨p, hp⟩ := h
        simpa [hp] using (single_le_sum (f := fun q : S =>
          if 2 ≤ (e q : ℕ) then boxWeight e else 0)
          (fun q _ => by unfold boxWeight; split_ifs <;> positivity) (mem_univ p))
      · exact sum_nonneg fun _ _ => by unfold boxWeight; split_ifs <;> positivity
    _ ≤ _ := by
      rw [sum_comm, sum_subtype S (fun _ => Iff.rfl), mul_sum]
      refine sum_le_sum fun p _ => ?_
      have h (e : Box S N) : (if 2 ≤ (e p : ℕ) then boxWeight e else 0) =
          (if 2 ≤ (e p : ℕ) then recip p ^ (e p : ℕ) else 0) *
            ∏ q ∈ univ.erase p, recip q ^ (e q : ℕ) := by
        split_ifs <;> simp [boxWeight_coordinate e p]
      simp_rw [h]
      rw [box_coordinate_sum p (fun a => if 2 ≤ (a : ℕ) then recip p ^ (a : ℕ) else 0),
        boxZ_coordinate N p]
      calc
        _ ≤ (recip p ^ 2 * geom N (recip p)) * ∏ q ∈ univ.erase p, geom N (recip q) :=
          mul_le_mul_of_nonneg_right (geom_tail_le N (by positivity))
            (prod_nonneg fun _ _ => geom_nonneg _ (by positivity))
        _ = _ := by ring

private theorem sum_pair_filter (S : Finset ℕ) (N : ℕ) (P : Box S N → Prop) [DecidablePred P] :
    (∑ a ∈ (boxPairs S N).filter (fun a => P a.2), recip (pairVal a)) =
      residueMass S N * ∑ e ∈ (univ : Finset (Box S N)).filter P, boxWeight e := by
  classical
  simp only [sum_filter, boxPairs, sum_product, pair_mass, residueMass]
  rw [sum_mul]
  simp_rw [mul_sum]
  exact sum_congr rfl fun w _ => sum_congr rfl fun e _ => by split_ifs <;> simp

private theorem sum_pair_image_le {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {D : Finset (ℕ × Box S N)} (hD : D ⊆ boxPairs S N) {A : Finset ℕ}
    (hA : ∀ a ∈ D, pairVal a ∈ A) {f : ℕ → ℝ} (hf : ∀ n ∈ A, 0 ≤ f n) :
    (∑ a ∈ D, f (pairVal a)) ≤ ∑ n ∈ A, f n := by
  classical
  rw [← sum_image (f := f) (g := pairVal) (fun a ha b hb => pairVal_inj hS (hD ha) (hD hb))]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hA) (fun n hn _ => hf n hn)

private theorem box_tail_le {S : Finset ℕ} (N : ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {x : ℝ} (hx : 1 < x) :
    (∑ e ∈ (univ : Finset (Box S N)).filter (fun e => ⌊x⌋₊ < boxVal e), boxWeight e) ≤
      boxZ S N * (∑ p ∈ S, log (p : ℝ) / ((p : ℝ) - 1)) / log x := by
  apply (le_div_iff₀ (log_pos hx)).2
  rw [sum_mul]
  calc
    _ ≤ ∑ e ∈ (univ : Finset (Box S N)).filter (fun e => ⌊x⌋₊ < boxVal e),
        boxWeight e * log (boxVal e : ℝ) :=
      sum_le_sum fun e he => mul_le_mul_of_nonneg_left
        (log_le_log (by linarith) (Nat.lt_of_floor_lt (mem_filter.1 he).2).le)
        (by unfold boxWeight; positivity)
    _ ≤ ∑ e : Box S N, boxWeight e * log (boxVal e : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ =>
        mul_nonneg (by unfold boxWeight; positivity)
          (log_nonneg (by exact_mod_cast boxVal_pos hS e))
    _ ≤ _ := box_log_moment N hS

private theorem exp_le_inv_sub {x : ℝ} (hx : x < 1) : exp x ≤ (1 - x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hx)]
  simpa only [mul_add, ← exp_neg, mul_comm (exp x), ← exp_add, neg_add_cancel,
    exp_zero, neg_add_eq_sub] using
    mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_nonneg x)

private theorem exp_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) :
    exp x ≤ 1 + 2 * x := by
  refine (exp_le_inv_sub (by linarith)).trans ?_
  rw [← one_div, div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]

private theorem geom_exp_bounds {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) :
    exp (x - x ^ 2) ≤ geom N x ∧ geom N x ≤ exp (x + 2 * x ^ 2) := by
  constructor
  · have hpos : 0 < 1 + x := by linarith
    have he : exp (x - x ^ 2) ≤ 1 + x := by
      apply (le_log_iff_exp_le hpos).1
      refine le_trans ?_ (one_sub_inv_le_log_of_pos hpos)
      rw [← one_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
      nlinarith only [pow_nonneg hx 3]
    have hs : geom N x = 1 + x * geom (N - 1) x := by
      nth_rw 1 [show N = (N - 1) + 1 by omega, geom_succ]
    exact he.trans (by rw [hs]; linarith [mul_le_mul_of_nonneg_left (geom_ge_one (N - 1) hx) hx])
  · calc
      _ ≤ (1 - x)⁻¹ := geom_inv_bound N hx (by linarith)
      _ ≤ 1 + (x + 2 * x ^ 2) := by
        rw [← one_div, div_le_iff₀ (by linarith)]
        nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
      _ ≤ _ := by linarith only [add_one_le_exp (x + 2 * x ^ 2)]

private def middleSq (N : ℕ) : ℝ := ∑ p ∈ middlePrimes N, recip p ^ 2

private theorem middle_prime {N p : ℕ} (hp : p ∈ middlePrimes N) : Nat.Prime p :=
  (mem_filter.1 hp).2

private theorem boxZ_exp_bounds {N : ℕ} (hN : 1 ≤ N) :
    exp (middleMass N - middleSq N) ≤ boxZ (middlePrimes N) N ∧
      boxZ (middlePrimes N) N ≤ exp (middleMass N + 2 * middleSq N) := by
  classical
  have hg (p : middlePrimes N) :=
    geom_exp_bounds hN (x := recip p) (by positivity) (by
      rw [div_le_iff₀ (show (0 : ℝ) < p by exact_mod_cast (middle_prime p.property).pos)]
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (middle_prime p.property).two_le
      linarith)
  have hv : middleMass N = ∑ p : middlePrimes N, recip p :=
    sum_subtype _ (fun _ => Iff.rfl) _
  have hs : middleSq N = ∑ p : middlePrimes N, recip p ^ 2 :=
    sum_subtype _ (fun _ => Iff.rfl) _
  rw [hv, hs, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, exp_sum, exp_sum, boxZ]
  exact ⟨prod_le_prod (fun p _ => exp_nonneg _) (fun p _ => (hg p).1),
    prod_le_prod (fun _ _ => geom_nonneg _ (by positivity)) (fun p _ => (hg p).2)⟩

private theorem harmonic_ge_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ harmonicReal N := by
  simpa [harmonicReal] using
    (single_le_sum (f := recip) (fun n _ => by positivity) (mem_Icc.2 ⟨le_rfl, hN⟩))

private theorem log_le_harmonic {N : ℕ} (hN : 1 ≤ N) :
    log (N : ℝ) ≤ harmonicReal N := by
  rw [show harmonicReal N = (harmonic N : ℝ) by
    simp only [harmonicReal, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]]
  exact (log_le_log (by exact_mod_cast hN) (by exact_mod_cast Nat.le_succ N)).trans
    (log_add_one_le_harmonic N)

private abbrev logScale (N : ℕ) := log (log (N : ℝ))

private theorem logScale_tendsto : Tendsto logScale atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem scale_pow_ge (k : ℕ) (hk : k ≠ 0) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c ≤ logScale N ^ k := by
  filter_upwards [logScale_tendsto.eventually_ge_atTop (max 1 c)] with N hN
  exact ((le_max_right _ _).trans hN).trans (le_self_pow₀ ((le_max_left _ _).trans hN) hk)

private theorem box_mass_approx :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ 4 ≤ logScale N ∧ middleSq N ≤ D / logScale N ^ 12 ∧
      harmonicReal N ≤ residueMass (middlePrimes N) N * boxZ (middlePrimes N) N ∧
      residueMass (middlePrimes N) N * boxZ (middlePrimes N) N ≤
        harmonicReal N * (1 + K / logScale N ^ 8) ∧
      residueMass (middlePrimes N) N * boxZ (middlePrimes N) N ≤ 2 * harmonicReal N ∧
      harmonicReal N * (1 - 2 * middleSq N) ≤ residueMass (middlePrimes N) N * exp (middleMass N) ∧
      residueMass (middlePrimes N) N * exp (middleMass N) ≤
        harmonicReal N * (1 + (K + 4 * D) / logScale N ^ 8) := by
  classical
  obtain ⟨C, hC, hlog⟩ := middlePrimes_sum_log_div_sub_one
  obtain ⟨D, hD, hsq⟩ := middlePrimes_sum_inv_sq
  let K := 2 + 2 * C
  refine ⟨K, D, by dsimp [K]; positivity, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), logScale_tendsto.eventually_ge_atTop 4,
    hlog, hsq, scale_pow_ge 8 (by decide) K, scale_pow_ge 12 (by decide) (2 * D)]
    with N hN hL hlog hsq hL8 hL12
  let S := middlePrimes N
  let L := logScale N
  let H := harmonicReal N
  let R := residueMass S N
  let Z := boxZ S N
  let B := R * Z
  let X := middleSq N
  let U := R * exp (middleMass N)
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have h8 : 0 < L ^ 8 := by positivity
  have h12 : 0 < L ^ 12 := by positivity
  have h16 : 0 < L ^ 16 := by positivity
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ => middle_prime
  have hH : 0 < H := (by norm_num : (0 : ℝ) < 1).trans_le (harmonic_ge_one (by omega))
  have hR : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  have hZ : 0 ≤ Z := prod_nonneg fun _ _ => geom_nonneg _ (by positivity)
  have hX : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hXD : X ≤ D / L ^ 12 := by simpa [X, middleSq, one_div, inv_pow] using hsq
  have hXhalf : X ≤ 1 / 2 := hXD.trans ((div_le_iff₀ h12).2 (by linarith))
  have hX8 : X ≤ D / L ^ 8 := hXD.trans
    (div_le_div_of_nonneg_left hD.le h8 (pow_le_pow_right₀ hL1 (by decide)))
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hln : 0 < log (N : ℝ) := log_pos hn
  let x := (N : ℝ) ^ ((L ^ 8)⁻¹)
  let T := ⌊x⌋₊
  have hxlog : log x = log (N : ℝ) / L ^ 8 := by
    rw [show log x = _ from log_rpow (by linarith : 0 < (N : ℝ)) _, div_eq_inv_mul]
  have hx : 1 < x := by rw [← log_pos_iff (by dsimp [x]; positivity)]; rw [hxlog]; positivity
  have hT : 1 ≤ T := Nat.floor_pos.2 hx.le
  have hBsum : (∑ a ∈ boxPairs S N, recip (pairVal a)) = B := sum_pair_mass S N
  have hBH : H ≤ B := by
    change (∑ n ∈ Icc 1 N, recip n) ≤ B
    rw [← hBsum, ← sum_box_filter_eq hS (Subset.refl _) recip]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hsmall : (∑ a ∈ (boxPairs S N).filter (fun a => ¬ T < boxVal a.2),
      recip (pairVal a)) ≤ harmonicReal (N * T) := by
    refine sum_pair_image_le hS (filter_subset _ _) (fun a ha => mem_Icc.2 ⟨
      pairVal_pos hS (mem_filter.1 ha).1, ?_⟩) (fun n _ => by positivity)
    exact Nat.mul_le_mul (mem_Icc.1 (mem_filter.1 (mem_product.1 (mem_filter.1 ha).1).1).1).2
      (Nat.le_of_not_gt (mem_filter.1 ha).2)
  have htail : (∑ a ∈ (boxPairs S N).filter (fun a => T < boxVal a.2),
      recip (pairVal a)) ≤ B * (C / L ^ 8) := by
    rw [sum_pair_filter S N (fun e => T < boxVal e)]
    calc
      _ ≤ R * (Z * (C / L ^ 8)) := mul_le_mul_of_nonneg_left ((box_tail_le N hS hx).trans ?_) hR
      _ = _ := by dsimp [B]; ring
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hZ) (log_nonneg hx.le)
    rw [hxlog] at h ⊢
    refine h.trans_eq ?_
    change (Z * (C * log (N : ℝ) / L ^ 16)) / (log (N : ℝ) / L ^ 8) = Z * (C / L ^ 8)
    rw [show L ^ 16 = L ^ 8 * L ^ 8 by ring]
    field_simp
  have hHH : harmonicReal (N * T) ≤ H * (1 + 1 / L ^ 8) := by
    have hh := harmonicReal_sub_le_log N (N * T) (by omega) (Nat.le_mul_of_pos_right _ hT)
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ (by linarith : (N : ℝ) ≠ 0)] at hh
    have htlog : log (T : ℝ) ≤ log x :=
      log_le_log (by exact_mod_cast hT) (Nat.floor_le (by linarith))
    rw [hxlog] at htlog
    have hh' := div_le_div_of_nonneg_right (log_le_harmonic (by omega : 1 ≤ N)) h8.le
    rw [mul_add, mul_one, mul_one_div]
    linarith only [hh, htlog, hh']
  have hBloc : B * (1 - C / L ^ 8) ≤ H * (1 + 1 / L ^ 8) := by
    have hs := sum_filter_add_sum_filter_not (boxPairs S N) (fun a => T < boxVal a.2)
      (fun a => recip (pairVal a))
    rw [hBsum] at hs
    linarith only [hs, hsmall, htail, hHH]
  have hδ : C / L ^ 8 ≤ 1 / 2 := (div_le_iff₀ h8).2 (by dsimp [K] at hL8; linarith)
  have hBerr : B ≤ H * (1 + K / L ^ 8) := by
    have h := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - C / L ^ 8 by linarith)
      (sub_nonneg.mpr hBH)
    rw [show K / L ^ 8 = 2 * (1 / L ^ 8 + C / L ^ 8) by dsimp [K]; ring]
    linarith only [h, hBloc]
  have hB2 : B ≤ 2 * H := hBerr.trans (by
    have hh := mul_le_mul_of_nonneg_left ((div_le_one h8).2 hL8) hH.le
    linarith only [hh])
  have ⟨hZlo, hZhi⟩ := boxZ_exp_bounds (by omega : 1 ≤ N)
  have hUlo : H * (1 - 2 * X) ≤ U := by
    have he : B ≤ U * exp (2 * X) := by
      simpa only [U, B, R, Z, S, X, exp_add, mul_assoc] using mul_le_mul_of_nonneg_left hZhi hR
    have he' := mul_le_mul_of_nonneg_right he (exp_nonneg (-(2 * X)))
    rw [mul_assoc U, ← exp_add, add_neg_cancel, exp_zero, mul_one] at he'
    exact ((mul_le_mul_of_nonneg_right hBH (by linarith : 0 ≤ 1 - 2 * X)).trans
      (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-(2 * X))])
        (hH.le.trans hBH))).trans he'
  have hUhi : U ≤ H * (1 + (K + 4 * D) / L ^ 8) := by
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZlo hR) (exp_nonneg X)
    change R * exp (middleMass N - X) * exp X ≤ B * exp X at he
    rw [mul_assoc R, ← exp_add, sub_add_cancel] at he
    have hBX : B * X ≤ 2 * H * (D / L ^ 8) :=
      mul_le_mul hB2 hX8 hX (by positivity)
    have h := he.trans (mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul hX hXhalf)
      (hH.le.trans hBH))
    change U ≤ B * (1 + 2 * X) at h
    rw [add_div, show 4 * D / L ^ 8 = 4 * (D / L ^ 8) by ring]
    linarith only [h, hBerr, hBX]
  exact ⟨hN, hL, hXD, hBH, hBerr, hB2, hUlo, hUhi⟩

/-! ### Atom deletion and permutation averaging -/

def omegaTotal (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p

private def atomSet (n : ℕ) : Finset (ℕ × ℕ) :=
  n.primeFactors.biUnion fun p => (Icc 1 (n.factorization p)).image (Prod.mk p)

private theorem atomMem {n p k : ℕ} :
    (p, k) ∈ atomSet n ↔ 1 ≤ k ∧ k ≤ n.factorization p := by
  simp only [atomSet, mem_biUnion, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, hk, rfl, rfl⟩
    exact hk
  · intro hk
    have hp : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    exact ⟨p, hp, k, hk, rfl, rfl⟩

private theorem atomCard (n : ℕ) : (atomSet n).card = omegaTotal n := by
  unfold atomSet omegaTotal
  rw [card_biUnion]
  · apply sum_congr rfl
    intro p _
    rw [card_image_of_injective _ (Prod.mk_right_injective p), Nat.card_Icc]
    omega
  · intro p _ q _ hpq
    apply disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    obtain ⟨l, _, h⟩ := mem_image.mp hy
    exact hpq (congrArg Prod.fst h).symm

private theorem atomDelete {p a m : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hm : m = p * a) :
    (p, m.factorization p) ∈ atomSet m ∧
      atomSet a = (atomSet m).erase (p, m.factorization p) := by
  have hf := Nat.factorization_mul hp.ne_zero (show a ≠ 0 by omega)
  rw [← hm, hp.factorization] at hf
  have ht : m.factorization p = 1 + a.factorization p := by simp [hf]
  refine ⟨atomMem.mpr ⟨by omega, le_rfl⟩, ?_⟩
  ext ⟨q, k⟩
  simp only [mem_erase, atomMem, ne_eq, Prod.mk.injEq]
  by_cases h : q = p
  · subst q
    simp only [true_and, ht]
    omega
  · simp [h, hf, Finsupp.single_eq_of_ne h]

private def atomUniverse (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (N ^ 2)).filter Nat.Prime) ×ˢ Icc 1 (Nat.log 2 (N ^ 2) + 1)

private theorem atomSubset {n N : ℕ} (hn : n ≤ N ^ 2) : atomSet n ⊆ atomUniverse N := by
  rintro ⟨p, k⟩ hk
  obtain ⟨hk₁, hk₂⟩ := atomMem.mp hk
  have hp : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpow : 2 ^ n.factorization p ≤ N ^ 2 :=
    (Nat.pow_le_pow_left hprime.two_le _).trans ((Nat.ordProj_le p
      (Nat.mem_primeFactors.mp hp).2.2).trans hn)
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hprime.pos, (Nat.le_of_mem_primeFactors hp).trans hn⟩, hprime⟩,
    mem_Icc.mpr ⟨hk₁, (hk₂.trans (Nat.le_log_of_pow_le (by decide) hpow)).trans (Nat.le_succ _)⟩⟩

private def atomFin (N n : ℕ) : Finset (Fin (atomUniverse N).card) :=
  ((atomSet n).subtype (· ∈ atomUniverse N)).map (atomUniverse N).equivFin.toEmbedding

private theorem atomFinCard {n N : ℕ} (hn : n ≤ N ^ 2) :
    (atomFin N n).card = (atomSet n).card := by
  simpa only [atomFin, card_map] using congrArg card (subtype_map_of_mem (atomSubset hn))

private theorem atomFinFaithful {a b N : ℕ} (ha : a ≤ N ^ 2) (hb : b ≤ N ^ 2)
    (h : atomFin N a = atomFin N b) : atomSet a = atomSet b := by
  have hs := (map_injective _ h)
  rw [← subtype_map_of_mem (atomSubset ha), ← subtype_map_of_mem (atomSubset hb), hs]

private theorem atomRep {A : Finset ℕ} {m : ℕ} {x : ℕ × ℕ} (hx : x ∈ representations A m) :
    x.2 ∈ A ∧ x.1.Prime ∧ m = x.1 * x.2 :=
  ⟨(mem_product.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩

private theorem atomBound {A : Finset ℕ} {N m : ℕ} (hA : A ⊆ Icc 1 N)
    (htwo : 1 < (representations A m).card) : m ≤ N ^ 2 := by
  obtain ⟨⟨p, a⟩, hx, ⟨q, b⟩, hy, hne⟩ := one_lt_card.mp htwo
  obtain ⟨ha, hp, hm⟩ := atomRep hx
  obtain ⟨hb, hq, hm'⟩ := atomRep hy
  change m = p * a at hm
  change m = q * b at hm'
  have he := hm.symm.trans hm'
  have hpq : p ≠ q := by
    rintro rfl
    exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he))
  have hd : p ∣ q * b := he ▸ dvd_mul_right p a
  have hpb := (hp.dvd_mul.mp hd).resolve_left (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hb' := mem_Icc.mp (hA hb)
  simpa [hm, pow_two] using Nat.mul_le_mul ((Nat.le_of_dvd hb'.1 hpb).trans hb'.2)
    (mem_Icc.mp (hA ha)).2

private def atomFamily (N : ℕ) (H : ℕ → Finset (Finset (Fin (atomUniverse N).card)))
    (σ : Equiv.Perm (Fin (atomUniverse N).card)) : Finset ℕ :=
  (Icc 1 N).filter fun n => (atomFin N n).map σ.toEmbedding ∈ H (atomFin N n).card

private theorem atomAdmissible {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N)
    (H : ℕ → Finset (Finset (Fin (atomUniverse N).card)))
    (hH : ∀ j, IsSimplexAdmissible r j (atomUniverse N).card (H j))
    (σ : Equiv.Perm (Fin (atomUniverse N).card)) : Admissible r N (atomFamily N H σ) := by
  let A := atomFamily N H σ
  let face (n : ℕ) := (atomFin N n).map σ.toEmbedding
  have hA : A ⊆ Icc 1 N := filter_subset _ _
  refine ⟨fun a ha => mem_Icc.mp (hA ha), fun m => ?_⟩
  by_cases htwo : 1 < (representations A m).card
  swap
  · change (representations A m).card ≤ r
    omega
  have hm := atomBound hA htwo
  have hNs : N ≤ N ^ 2 := by nlinarith
  have hinterval {x : ℕ × ℕ} (hx : x ∈ representations A m) :=
    mem_Icc.mp (hA (atomRep hx).1)
  have hdel {x : ℕ × ℕ} (hx : x ∈ representations A m) :=
    atomDelete (atomRep hx).2.1 (hinterval hx).1 (atomRep hx).2.2
  have hshape {x : ℕ × ℕ} (hx : x ∈ representations A m) :
      face x.2 ⊆ face m ∧ (face x.2).card + 1 = (face m).card := by
    obtain ⟨htop, he⟩ := hdel hx
    refine ⟨map_subset_map.mpr (map_subset_map.mpr (subtype_mono ?_)), ?_⟩
    · exact he ▸ erase_subset _ _
    · simp only [face, card_map, atomFinCard ((hinterval hx).2.trans hNs), atomFinCard hm,
        he, card_erase_add_one htop]
  let j := (face m).card - 1
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (representations A m).card)
  have hc : (face m).card = j + 1 := by
    have := (hshape hz).2
    dsimp [j]
    omega
  apply le_trans _ ((hH j).2 (face m) hc)
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => face x.2)
  · intro x hx
    obtain ⟨hsub, hcard⟩ := hshape hx
    have hj : (atomFin N x.2).card = j := by simpa [face, hc] using hcard
    exact mem_filter.mpr ⟨hj ▸ (mem_filter.mp (atomRep hx).1).2, hsub⟩
  · intro x hx y hy he
    have hab := atomFinFaithful ((hinterval hx).2.trans hNs) ((hinterval hy).2.trans hNs)
      (map_injective σ.toEmbedding he)
    rw [(hdel hx).2, (hdel hy).2] at hab
    have hp := congrArg Prod.fst ((erase_inj _ (hdel hx).1).mp hab)
    change x.1 = y.1 at hp
    apply Prod.ext hp
    apply Nat.eq_of_mul_eq_mul_left (atomRep hx).2.1.pos
    rw [← (atomRep hx).2.2, hp, ← (atomRep hy).2.2]

/-- Each target of the same size has equally many permutation preimages. -/
private theorem atomPermCount {m : ℕ} (s : Finset (Fin m)) (H : Finset (Finset (Fin m)))
    (hH : ∀ t ∈ H, t.card = s.card) (d : ℝ)
    (hd : (H.card : ℝ) = d * (m.choose s.card : ℝ)) :
    ((univ.filter (fun σ : Equiv.Perm (Fin m) => s.map σ.toEmbedding ∈ H)).card : ℝ) =
      d * Fintype.card (Equiv.Perm (Fin m)) := by
  classical
  let f (σ : Equiv.Perm (Fin m)) := s.map σ.toEmbedding
  let k := (univ.filter (fun σ => f σ = s)).card
  have hfiber (t : Finset (Fin m)) (ht : t.card = s.card) :
      (univ.filter (fun σ => f σ = t)).card = k := by
    let e := Finset.equivOfCardEq ht
    let τ := e.extendSubtype
    have hts : t.map τ.toEmbedding = s := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact e.extendSubtype_mem y hy
      · simp [ht]
    apply card_equiv (Equiv.mulLeft τ)
    intro σ
    change (σ ∈ univ.filter (fun g => f g = t)) ↔
      τ * σ ∈ univ.filter (fun g => f g = s)
    simp only [mem_filter, mem_univ, true_and]
    have hcomp : f (τ * σ) = (f σ).map τ.toEmbedding := by
      change s.map _ = (s.map _).map _
      rw [Finset.map_map]
      rfl
    rw [hcomp, ← hts, Finset.map_inj]
  have hcount (G : Finset (Finset (Fin m))) (hG : ∀ t ∈ G, t.card = s.card) :
      (univ.filter (fun σ => f σ ∈ G)).card = G.card * k := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat fun t ht => hfiber t (hG t ht)
  let J := (univ : Finset (Fin m)).powersetCard s.card
  have hall := hcount J fun t ht => (mem_powersetCard.mp ht).2
  have hfull : univ.filter (fun σ => f σ ∈ J) = univ := by ext; simp [J, f]
  rw [hfull, card_univ] at hall
  have htotal : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = (m.choose s.card : ℝ) * k := by
    exact_mod_cast (by simpa [J] using hall : Fintype.card (Equiv.Perm (Fin m)) = m.choose s.card * k)
  change ((univ.filter (fun σ => f σ ∈ H)).card : ℝ) = _
  rw [hcount H hH, Nat.cast_mul, hd, htotal, mul_assoc]

private theorem atomMassLe {r N : ℕ} {A : Finset ℕ} (hA : Admissible r N A) :
    (reciprocalMass A : ℝ) ≤ maxMass r N := by
  unfold maxMass
  refine le_csSup ?_ ⟨A, hA, rfl⟩
  refine ⟨(reciprocalMass (Icc 1 N) : ℝ), ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  apply Rat.cast_le.mpr
  apply sum_le_sum_of_subset_of_nonneg (fun b hb => mem_Icc.mpr (hB.1 b hb))
  intros
  positivity

/-- The finite permutation average of admissible reciprocal masses gives Eq. (7). -/
theorem harmonic_turanLim_le_maxMass {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((1 : ℝ) / (n : ℝ)) * turanLim r (omegaTotal n) ≤ maxMass r N := by
  classical
  let m := (atomUniverse N).card
  choose H hH hsize using fun j => exists_simplexAdmissible_attainer r j m
  let c : ℝ := Fintype.card (Equiv.Perm (Fin m))
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin m))
  let accepted (n : ℕ) (σ : Equiv.Perm (Fin m)) :=
    (atomFin N n).map σ.toEmbedding ∈ H (atomFin N n).card
  have hmass (σ : Equiv.Perm (Fin m)) :
      (reciprocalMass (atomFamily N H σ) : ℝ) =
        ∑ n ∈ Icc 1 N, if accepted n σ then (1 : ℝ) / n else 0 := by
    simp only [reciprocalMass, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [atomFamily, sum_filter]
  have hrow (n : ℕ) :
      (∑ σ, if accepted n σ then (1 : ℝ) / n else 0) =
        ((1 : ℝ) / n) * (turanDensityFinite r (atomFin N n).card m : ℝ) * c := by
    have hcount := atomPermCount (atomFin N n) _ (hH _).1 _ (hsize _)
    change ((univ.filter (accepted n)).card : ℝ) = _ at hcount
    rw [← sum_filter, sum_const, nsmul_eq_mul, hcount]
    ring
  apply le_of_mul_le_mul_right ?_ hc
  rw [sum_mul]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ σ, if accepted n σ then (1 : ℝ) / n else 0 := by
      apply sum_le_sum
      intro n hn
      have hNs : N ≤ N ^ 2 := by nlinarith
      have hj := (atomFinCard ((mem_Icc.mp hn).2.trans hNs)).trans (atomCard n)
      rw [hrow, ← hj]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (turanLim_le_finite r _ m (by simpa [m] using (atomFin N n).card_le_univ)) (by positivity)) hc.le
    _ = ∑ σ, (reciprocalMass (atomFamily N H σ) : ℝ) := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => (hmass σ).symm
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), maxMass r N :=
      sum_le_sum fun σ _ => atomMassLe (atomAdmissible hr hN H hH σ)
    _ = maxMass r N * c := by simp [c, mul_comm]

/-! ### Outside-prime moment and tail -/

def omegaOutside (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors \ S, n.factorization p

-- Successive differences of (3/2)^a give the weights in the divisor sum.
private def momentCoeff : ℕ → ℝ
  | 0 => 1
  | a + 1 => (3 / 2 : ℝ) ^ a / 2

private theorem momentCoeff_nonneg (a : ℕ) : 0 ≤ momentCoeff a := by
  cases a <;> simp only [momentCoeff] <;> positivity

private theorem moment_prime_expansion {p n N : ℕ} (hp : p.Prime) (hn : 0 < n) (hnN : n ≤ N) :
    (3 / 2 : ℝ) ^ n.factorization p =
      ∑ a : Fin (N + 1), if p ^ (a : ℕ) ∣ n then momentCoeff a else 0 := by
  have hv : n.factorization p ≤ N := by
    rw [n.factorization_def hp]
    exact (Nat.padicValNat_le_self n).trans hnN
  have htel (v : ℕ) : ∑ a ∈ range (v + 1), momentCoeff a = (3 / 2 : ℝ) ^ v := by
    induction v with
    | zero => simp [momentCoeff]
    | succ v ih => rw [sum_range_succ, ih, momentCoeff, pow_succ]; ring
  rw [← htel, Fin.sum_univ_eq_sum_range (fun a => if p ^ a ∣ n then momentCoeff a else 0),
    ← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hn.ne']
  omega

private theorem moment_multiples (N d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (Icc 1 N).filter (d ∣ ·), (1 : ℝ) / n ≤ harmonicReal N / d := by
  calc
    _ ≤ ∑ n ∈ (Icc 1 N).image (d * ·), (1 : ℝ) / n := by
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
      obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
      obtain ⟨hk, hN⟩ := mem_Icc.mp hn
      exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨by by_contra! h; simp [show k = 0 by omega] at hk,
        (Nat.le_mul_of_pos_left k hd).trans hN⟩, rfl⟩
    _ ≤ ∑ k ∈ Icc 1 N, (1 : ℝ) / ((d * k : ℕ) : ℝ) := sum_image_le_of_nonneg (by intros; positivity)
    _ = _ := by simp [harmonicReal, div_eq_mul_inv, mul_comm, mul_sum]

private theorem moment_local (p N : ℕ) (hp : p.Prime) :
    (∑ a : Fin (N + 1), momentCoeff a / (p : ℝ) ^ (a : ℕ)) ≤
      (if p = 2 then 2 else 1) * exp (1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  let x := (3 / 2 : ℝ) / p
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := (div_lt_one hp0).2 (by linarith)
  have hg : (∑ a ∈ range N, x ^ a) ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg hx N]
  have hgeom : (∑ a : Fin (N + 1), momentCoeff a / (p : ℝ) ^ (a : ℕ)) ≤
      1 + 1 / (2 * p - 3 : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => momentCoeff a / (p : ℝ) ^ a), sum_range_succ']
    simp only [momentCoeff, pow_zero, div_one]
    have he (a : ℕ) : (3 / 2 : ℝ) ^ a / 2 / (p : ℝ) ^ (a + 1) =
        x ^ a / (2 * p) := by rw [pow_succ]; simp [x, div_pow]; ring
    simp_rw [he]
    rw [← sum_div]
    have heq : 1 / (1 - x) / (2 * p) = 1 / (2 * p - 3 : ℝ) := by
      dsimp [x]
      field_simp
    linarith [div_le_div_of_nonneg_right hg (show 0 ≤ 2 * (p : ℝ) by positivity), heq]
  refine hgeom.trans ?_
  by_cases h : p = 2
  · subst p
    norm_num
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by have := hp.two_le; omega)
    simp only [if_neg h, one_mul]
    have := one_div_le_one_div_of_le hp0 (show (p : ℝ) ≤ 2 * p - 3 by linarith)
    linarith [add_one_le_exp (1 / (p : ℝ))]

private def momentPrimes (S : Finset ℕ) (N : ℕ) := (Icc 1 N).filter Nat.Prime \ S

private theorem outside_moment (S : Finset ℕ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / n * (3 / 2 : ℝ) ^ omegaOutside S n ≤
      harmonicReal N * (2 * exp (∑ p ∈ momentPrimes S N, (1 : ℝ) / p)) := by
  classical
  let Q := momentPrimes S N
  have prime (p : Q) : (p : ℕ).Prime := (mem_filter.mp (mem_sdiff.mp p.2).1).2
  let D (e : Q → Fin (N + 1)) := ∏ p : Q, (p : ℕ) ^ (e p : ℕ)
  let W (e : Q → Fin (N + 1)) := ∏ p : Q, momentCoeff (e p)
  have hD (e : Q → Fin (N + 1)) : 0 < D e :=
    prod_pos fun p _ => pow_pos (prime p).pos _
  have hW (e : Q → Fin (N + 1)) : 0 ≤ W e :=
    prod_nonneg fun p _ => momentCoeff_nonneg _
  have hdvd (e : Q → Fin (N + 1)) (n : ℕ) :
      (∀ p : Q, (p : ℕ) ^ (e p : ℕ) ∣ n) ↔ D e ∣ n := by
    refine ⟨Fintype.prod_dvd_of_isRelPrime ?_, fun h p => (dvd_prod_of_mem _ (mem_univ p)).trans h⟩
    intro p q hpq
    exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.pow _ _
      ((Nat.coprime_primes (prime p) (prime q)).mpr (Subtype.coe_ne_coe.mpr hpq)))
  have expand (n : ℕ) (hn : n ∈ Icc 1 N) :
      (3 / 2 : ℝ) ^ omegaOutside S n =
        ∑ e : Q → Fin (N + 1), if D e ∣ n then W e else 0 := by
    obtain ⟨hn₁, hnN⟩ := mem_Icc.mp hn
    have hs : omegaOutside S n = ∑ p : Q, n.factorization (p : ℕ) := by
      rw [sum_coe_sort]
      apply sum_subset
      · intro p hp
        obtain ⟨h, hs⟩ := mem_sdiff.mp hp
        obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hp.pos, (Nat.le_of_dvd hn₁ hd).trans hnN⟩, hp⟩, hs⟩
      · intro p hp h
        apply Finsupp.notMem_support_iff.mp
        rw [Nat.support_factorization]
        exact fun h' => h (mem_sdiff.mpr ⟨h', (mem_sdiff.mp hp).2⟩)
    rw [hs, ← prod_pow_eq_pow_sum]
    simp_rw [moment_prime_expansion (N := N) (prime _) hn₁ hnN]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun e _ => by simp only [prod_ite_zero, mem_univ, forall_const, hdvd, W]
  have hH : 0 ≤ harmonicReal N := sum_nonneg fun _ _ => by positivity
  calc
    _ = ∑ e : Q → Fin (N + 1), W e * ∑ n ∈ (Icc 1 N).filter (D e ∣ ·), (1 : ℝ) / n := by
      simp_rw [sum_filter, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [expand n hn, mul_sum]
      exact sum_congr rfl fun e _ => by split_ifs <;> simp [mul_comm]
    _ ≤ ∑ e : Q → Fin (N + 1), W e * (harmonicReal N / D e) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (moment_multiples N _ (hD e)) (hW e)
    _ = harmonicReal N * ∏ p : Q, ∑ a : Fin (N + 1), momentCoeff a / (p : ℝ) ^ (a : ℕ) := by
      rw [Fintype.prod_sum, mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [D, W, Nat.cast_prod, Nat.cast_pow, prod_div_distrib]
      ring
    _ ≤ harmonicReal N * ∏ p ∈ Q, (if p = 2 then 2 else 1) * exp (1 / (p : ℝ)) := by
      rw [← prod_coe_sort Q]
      exact mul_le_mul_of_nonneg_left (prod_le_prod (fun p _ =>
        sum_nonneg fun a _ => div_nonneg (momentCoeff_nonneg _) (by positivity))
        (fun p _ => moment_local _ N (prime p))) hH
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_ite_eq', ← exp_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by split <;> norm_num) (exp_pos _).le) hH

private theorem outside_tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ h : ℕ,
    (h : ℝ) ≤ C * log (log (log (N : ℝ))) ∧
      (∑ n ∈ (Icc 1 N).filter (fun n => h < omegaOutside (middlePrimes N) n), (1 : ℝ) / n) ≤
        harmonicReal N * (2 / (log (log (N : ℝ))) ^ 8) := by
  obtain ⟨A, hA, hfull⟩ := mertens_second_bounded
  obtain ⟨B, hB, hmiddle⟩ := middleMass_sub_log_log_le
  let k := (A + B + 8) / log (3 / 2 : ℝ)
  have hb : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k + 1, by positivity, ?_⟩
  have htend : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (3 : ℕ), htend.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp htend).eventually_ge_atTop 1, hmiddle] with N hN hL hlog hm
  let L := log (log (N : ℝ))
  change 1 ≤ L at hL
  change 1 ≤ log L at hlog
  let S := middlePrimes N
  let mass := ∑ p ∈ momentPrimes S N, (1 : ℝ) / p
  have hsub : S ⊆ (Icc 1 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpI, hp⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, (mem_Icc.mp hpI).2.trans ?_⟩, hp⟩
    exact Nat.floor_le_of_le (rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ N by omega))
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))
  -- Subtract the middle-prime lower bound from Mertens’ upper bound for all primes up to N.
  have hmass : mass ≤ (A + B) * log L := by
    have hid : mass + middleMass N = ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / p :=
      sum_sdiff hsub
    have hf := (abs_le.mp (hfull N hN)).2
    have hm' := (abs_le.mp hm).1
    change _ - L ≤ A at hf
    change -(B * log L) ≤ middleMass N - L at hm'
    linarith only [hid, hf, hm', mul_le_mul_of_nonneg_left hlog hA.le]
  let h := ⌈k * log L⌉₊
  refine ⟨h, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (mul_nonneg hk.le (by linarith : 0 ≤ log L))
    change (h : ℝ) ≤ (k + 1) * log L
    dsimp [h]
    linarith
  have hscale : exp mass * L ^ 8 ≤ (3 / 2 : ℝ) ^ h := by
    have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil (k * log L)) hb.le
    have he : k * log (3 / 2 : ℝ) = A + B + 8 := div_mul_cancel₀ _ hb.ne'
    have hlogscale : mass + 8 * log L ≤ (h : ℝ) * log (3 / 2 : ℝ) := by
      change k * log L * log (3 / 2 : ℝ) ≤ (h : ℝ) * log (3 / 2 : ℝ) at hh
      linarith only [hmass, hh, congrArg (· * log L) he]
    have := exp_le_exp.mpr hlogscale
    rw [exp_add, show (8 : ℝ) = (8 : ℕ) by norm_num, exp_nat_mul, exp_nat_mul,
      exp_log (by linarith : 0 < L), exp_log (by norm_num : 0 < (3 / 2 : ℝ))] at this
    exact this
  let T := (Icc 1 N).filter (fun n => h < omegaOutside S n)
  have hmarkov : (∑ n ∈ T, (1 : ℝ) / n) * (3 / 2 : ℝ) ^ h ≤
      harmonicReal N * (2 * exp mass) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ n ∈ T, (1 : ℝ) / n * (3 / 2 : ℝ) ^ omegaOutside S n :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hn).2.le) (by positivity)
      _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / n * (3 / 2 : ℝ) ^ omegaOutside S n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := outside_moment S N
  have hpow : 0 < (3 / 2 : ℝ) ^ h := by positivity
  have hratio : exp mass / (3 / 2 : ℝ) ^ h ≤ 1 / L ^ 8 := by
    apply (div_le_div_iff₀ hpow (pow_pos (by linarith : 0 < L) 8)).mpr
    simpa only [one_mul] using hscale
  have hH : 0 ≤ harmonicReal N := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ harmonicReal N * (2 * exp mass) / (3 / 2 : ℝ) ^ h := (le_div_iff₀ hpow).mpr hmarkov
    _ = harmonicReal N * (2 * (exp mass / (3 / 2 : ℝ) ^ h)) := by ring
    _ ≤ harmonicReal N * (2 * (1 / L ^ 8)) := by gcongr
    _ = _ := by dsimp [L]; ring

/-! ### Squarefree weights and the factorial series -/

private abbrev symmetricWeight (p : ℕ) : ℝ := 1 / (p : ℝ)
private abbrev symmetricMass (S : Finset ℕ) := ∑ p ∈ S, symmetricWeight p
private abbrev symmetricSquares (S : Finset ℕ) := ∑ p ∈ S, symmetricWeight p ^ 2
private abbrev symmetricElem (S : Finset ℕ) (j : ℕ) :=
  ∑ E ∈ S.powersetCard j, ∏ p ∈ E, symmetricWeight p
private abbrev symmetricOrdered (S : Finset ℕ) (j : ℕ) :=
  (j.factorial : ℝ) * symmetricElem S j

private theorem symmetric_ordered_succ (S : Finset ℕ) (j : ℕ) :
    symmetricOrdered S (j + 1) = ∑ p ∈ S, symmetricWeight p * symmetricOrdered (S.erase p) j := by
  classical
  have slice (p : ℕ) (hp : p ∈ S) :
      symmetricWeight p * symmetricElem (S.erase p) j =
        ∑ E ∈ (S.powersetCard (j + 1)).filter (p ∈ ·), ∏ q ∈ E, symmetricWeight q := by
    unfold symmetricElem
    rw [mul_sum]
    have hn (E : Finset ℕ) (hE : E ∈ (S.erase p).powersetCard j) : p ∉ E :=
      fun h => notMem_erase p S ((mem_powersetCard.mp hE).1 h)
    refine sum_bij' (fun E _ => insert p E) (fun E _ => E.erase p) ?_ ?_ ?_ ?_ ?_
    · intro E hE
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hE
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hp, hsub.trans
        (erase_subset ..)⟩, by rw [card_insert_of_notMem (hn E hE), hc]⟩, mem_insert_self ..⟩
    · intro E hE
      obtain ⟨h, hpE⟩ := mem_filter.mp hE
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨erase_subset_erase p hsub, by rw [card_erase_of_mem hpE, hc]; omega⟩
    · exact fun E h => erase_insert (hn E h)
    · exact fun E h => insert_erase (mem_filter.mp h).2
    · exact fun E h => (prod_insert (hn E h)).symm
  have faces :
      (∑ p ∈ S, symmetricWeight p * symmetricElem (S.erase p) j) =
        (j + 1 : ℝ) * symmetricElem S (j + 1) := by
    rw [sum_congr rfl slice]
    simp_rw [sum_filter]
    rw [sum_comm]
    unfold symmetricElem
    rw [mul_sum]
    refine sum_congr rfl fun E hE => ?_
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hE
    rw [sum_ite_mem, inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul, hc, Nat.cast_add_one]
  simp only [symmetricOrdered, mul_left_comm (symmetricWeight _) (j.factorial : ℝ),
    ← mul_sum, faces, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  ring

private theorem symmetric_deficit_nonneg (S : Finset ℕ) (j : ℕ) :
    symmetricOrdered S j ≤ symmetricMass S ^ j := by
  induction j generalizing S with
  | zero => simp [symmetricOrdered, symmetricElem]
  | succ j ih =>
    rw [symmetric_ordered_succ, pow_succ', symmetricMass, sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ((ih _).trans ?_) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (sum_le_sum_of_subset_of_nonneg
      (erase_subset p S) (fun _ _ _ => by positivity)) j

private theorem symmetric_step (S : Finset ℕ) (n : ℕ) (C : ℝ)
    (hC : ∀ p ∈ S, symmetricMass (S.erase p) ^ n - symmetricOrdered (S.erase p) n ≤ C) :
    symmetricMass S ^ (n + 1) - symmetricOrdered S (n + 1) ≤
      symmetricSquares S * (n * symmetricMass S ^ (n - 1)) + symmetricMass S * C := by
  have point (p : ℕ) (hp : p ∈ S) :
      symmetricMass S ^ n - symmetricOrdered (S.erase p) n ≤
        symmetricWeight p * (n * symmetricMass S ^ (n - 1)) + C := by
    have h := S.sum_erase_add symmetricWeight hp
    have hx : 0 ≤ symmetricWeight p := by positivity
    have hv : symmetricMass (S.erase p) ≤ symmetricMass S := by unfold symmetricMass; linarith
    have hd := (le_abs_self _).trans (abs_pow_sub_pow_le (symmetricMass S) (symmetricMass (S.erase p)) n)
    rw [abs_of_nonneg (sub_nonneg.mpr hv), abs_of_nonneg (by positivity : 0 ≤ symmetricMass S),
      abs_of_nonneg (by positivity : 0 ≤ symmetricMass (S.erase p)), max_eq_left hv,
      show symmetricMass S - symmetricMass (S.erase p) = symmetricWeight p by linarith,
      mul_assoc] at hd
    linarith [hC p hp]
  rw [symmetric_ordered_succ, pow_succ', symmetricMass, sum_mul, ← sum_sub_distrib,
    symmetricSquares, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := mul_le_mul_of_nonneg_left (point p hp) (by positivity : 0 ≤ symmetricWeight p)
  linarith only [h]

private theorem symmetric_ordered_deficit (S : Finset ℕ) (k : ℕ) :
    symmetricMass S ^ (k + 2) - symmetricOrdered S (k + 2) ≤
      ((k + 2 : ℝ) * (k + 1) / 2) * symmetricSquares S * symmetricMass S ^ k := by
  induction k generalizing S with
  | zero =>
    have h := symmetric_step S 1 0 (fun p _ => by
      simp only [symmetricOrdered, symmetricElem, powersetCard_one, sum_map, Function.Embedding.coeFn_mk,
        prod_singleton, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, symmetricMass, sub_self, le_refl])
    simpa using h
  | succ k ih =>
    let C := ((k + 2 : ℝ) * (k + 1) / 2) * symmetricSquares S * symmetricMass S ^ k
    have h := symmetric_step S (k + 2) C (fun p _ => (ih (S.erase p)).trans (by
      dsimp only [C]
      gcongr <;> apply sum_le_sum_of_subset_of_nonneg (erase_subset p S) <;> intros <;> positivity))
    calc
      _ ≤ _ := h
      _ = _ := by dsimp [C]; push_cast; simp only [pow_succ]; ring

private theorem symmetric_collision (S : Finset ℕ) (k : ℕ) :
    0 ≤ symmetricMass S ^ (k + 2) / ((k + 2).factorial : ℝ) - symmetricElem S (k + 2) ∧
    symmetricMass S ^ (k + 2) / ((k + 2).factorial : ℝ) - symmetricElem S (k + 2) ≤
      (symmetricSquares S / 2) * (symmetricMass S ^ k / (k.factorial : ℝ)) := by
  have hf : 0 < ((k + 2).factorial : ℝ) := by positivity
  constructor
  · apply sub_nonneg.mpr
    exact (le_div_iff₀ hf).mpr (by simpa only [symmetricOrdered, mul_comm] using symmetric_deficit_nonneg S (k+2))
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hf).mpr
    refine (sub_le_iff_le_add.mp (symmetric_ordered_deficit S k)).trans_eq ?_
    unfold symmetricOrdered
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private theorem symmetric_poisson_lower_half (S : Finset ℕ) (r h : ℕ) :
    (∑' j : ℕ, turanLim r (j + h) * symmetricMass S ^ j / (j.factorial : ℝ)) ≤
      (∑ E ∈ S.powerset, (∏ p ∈ E, symmetricWeight p) * turanLim r (E.card + h)) +
      (symmetricSquares S / 2) * Real.exp (symmetricMass S) := by
  let a (j : ℕ) := symmetricElem S j * turanLim r (j + h)
  let d : ℕ → ℝ
    | 0 | 1 => 0
    | k + 2 => (symmetricSquares S / 2) * (symmetricMass S ^ k / (k.factorial : ℝ))
  have ha : HasSum a (∑ E ∈ S.powerset, (∏ p ∈ E, symmetricWeight p) * turanLim r (E.card + h)) := by
    rw [sum_powerset]
    have layers (j : ℕ) :
        (∑ E ∈ S.powersetCard j, (∏ p ∈ E, symmetricWeight p) * turanLim r (E.card + h)) = a j := by
      unfold a symmetricElem
      rw [sum_mul]
      exact sum_congr rfl fun E hE => by rw [(mem_powersetCard.mp hE).2]
    simp_rw [layers]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hc : S.card < j := by simp only [mem_range] at hj; omega
    simp [a, symmetricElem, powersetCard_eq_empty.mpr hc]
  have hd : HasSum d ((symmetricSquares S / 2) * Real.exp (symmetricMass S)) := by
    apply (hasSum_nat_add_iff' 2).mp
    simpa [d, sum_range_succ, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (symmetricMass S)).mul_left (symmetricSquares S / 2)
  apply hasSum_le _ (summable_turanLim_poisson r h (symmetricMass S)).hasSum (ha.add hd)
  intro j
  change _ ≤ a j + d j
  match j with
  | 0 => simp [a, d, symmetricElem]
  | 1 => simp [a, d, symmetricElem, powersetCard_one, symmetricMass, mul_comm]
  | k + 2 =>
    obtain ⟨hn, hu⟩ := symmetric_collision S k
    have ht := mul_le_of_le_one_left hn (turanLim_le_one r (k + 2 + h))
    have hb := ht.trans hu
    rw [mul_sub] at hb
    simpa only [a, d, mul_div_assoc, mul_comm (symmetricElem S (k + 2))] using
      (sub_le_iff_le_add'.mp hb)

private theorem symmetric_faces {r N j w : ℕ} {A S : Finset ℕ}
    (hA : Admissible r N A) (hS : ∀ p ∈ S, p.Prime) (hw : 0 < w)
    (T : Finset ℕ) (hT : T ⊆ S) (hc : T.card = j + 1) :
    (((S.powersetCard j).filter (fun E => w * (∏ p ∈ E, p) ∈ A)).filter (· ⊆ T)).card ≤ r := by
  classical
  let K := ((S.powersetCard j).filter (fun E => w * (∏ p ∈ E, p) ∈ A)).filter (· ⊆ T)
  let m := w * ∏ p ∈ T, p
  have missing (E : K) : ∃ p ∉ E.val, insert p E.val = T := by
    obtain ⟨h, hs⟩ := mem_filter.mp E.property
    exact exists_eq_insert_iff.mpr ⟨hs, by rw [(mem_powersetCard.mp (mem_filter.mp h).1).2, hc]⟩
  choose p hp heq using missing
  have hpT (E : K) : p E ∈ T := heq E ▸ mem_insert_self ..
  have hmpos : 0 < m := Nat.mul_pos hw (prod_pos fun q hq => (hS q (hT hq)).pos)
  have repr (E : K) : (p E, w * ∏ a ∈ E.val, a) ∈ representations A m := by
    have hmem := (mem_filter.mp (mem_filter.mp E.property).1).2
    have hm : m = p E * (w * ∏ a ∈ E.val, a) := by
      dsimp only [m]
      rw [← heq E, prod_insert (hp E)]
      ring
    have hle : p E ≤ m := Nat.le_of_dvd hmpos ⟨_, hm⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hmem⟩,
      hS _ (hT (hpT E)), hm⟩
  refine (card_le_card_of_injective (f := fun E : K => (⟨_, repr E⟩ : representations A m)) ?_).trans (hA.2 m)
  intro E F h
  have he : p E = p F := congrArg (fun z : representations A m => z.val.1) h
  apply Subtype.ext
  calc
    E.val = T.erase (p E) := by rw [← heq E, erase_insert (hp E)]
    _ = F.val := by rw [he, ← heq F, erase_insert (hp F)]

private theorem symmetric_turan_upper {r N : ℕ} {A : Finset ℕ} (hr : 2 ≤ r)
    (hA : Admissible r N A) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {w : ℕ} (hw : 0 < w) :
    (∑ E ∈ S.powerset.filter (fun E => w * (∏ p ∈ E, p) ∈ A), ∏ p ∈ E, (1 : ℝ) / (p : ℝ)) ≤
      ∑' j : ℕ, turanLim r j * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ j / (Nat.factorial j : ℝ) := by
  classical
  let F (j : ℕ) := (S.powersetCard j).filter (fun E => w * (∏ p ∈ E, p) ∈ A)
  have hc {j E} (h : E ∈ F j) := mem_powersetCard.mp (mem_filter.mp h).1
  have layer (j : ℕ) :
      (∑ E ∈ F j, ∏ p ∈ E, symmetricWeight p) ≤
        turanLim r j * symmetricMass S ^ j / (j.factorial : ℝ) := by
    cases j with
    | zero =>
      simp only [F, powersetCard_zero, turanLim_zero (by omega : 1 ≤ r), pow_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      by_cases hwA : w ∈ A <;> simp [sum_filter, hwA]
    | succ j =>
      rcases S.eq_empty_or_nonempty with h | hs
      · have he : S.powersetCard (j + 1) = ∅ := powersetCard_eq_empty.mpr (by simp [h])
        simp only [F, he, filter_empty, sum_empty]
        have := turanLim_nonneg r (j + 1)
        positivity
      have hv : 0 < symmetricMass S := sum_pos (fun p hp => by
        have := (hS p hp).pos
        exact one_div_pos.mpr (Nat.cast_pos.mpr this)) hs
      have h := weighted_simplex_sum_le_turanLim hr (Nat.succ_pos j) S
        (fun p => symmetricWeight p / symmetricMass S) (fun _ _ => by positivity)
        (by rw [← sum_div]; exact div_self hv.ne') (F (j + 1))
        (fun _ he => hc he) (symmetric_faces hA hS hw)
      have norm : (∑ E ∈ F (j + 1), ∏ p ∈ E, symmetricWeight p / symmetricMass S) =
          (∑ E ∈ F (j + 1), ∏ p ∈ E, symmetricWeight p) / symmetricMass S ^ (j + 1) := by
        rw [sum_div]
        refine sum_congr rfl fun E hE => ?_
        rw [prod_div_distrib, prod_const, (hc hE).2]
      rw [norm, ← mul_div_assoc] at h
      exact (le_div_iff₀ (by positivity)).mpr (by
        rw [mul_comm (∑ E ∈ _, _)]
        exact (div_le_iff₀ (pow_pos hv _)).mp h)
  have hs : Summable (fun j : ℕ => turanLim r j * symmetricMass S ^ j / (j.factorial : ℝ)) := by
    simpa only [Nat.add_zero] using summable_turanLim_poisson r 0 (symmetricMass S)
  rw [sum_filter, sum_powerset]
  calc
    _ ≤ ∑ j ∈ range (S.card + 1), turanLim r j * symmetricMass S ^ j / (j.factorial : ℝ) :=
      sum_le_sum fun j _ => by simpa only [F, sum_filter] using layer j
    _ ≤ _ := hs.sum_le_tsum _ (fun j _ => by
      have := turanLim_nonneg r j
      positivity)

private def boxDegree {S : Finset ℕ} {N : ℕ} (e : Box S N) : ℕ := ∑ p : S, (e p : ℕ)

private def subsetBox {S : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (E : Finset ℕ) : Box S N :=
  fun p => if (p : ℕ) ∈ E then ⟨1, Nat.lt_succ_of_le hN⟩ else 0

private theorem subsetBox_apply {S E : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (p : S) :
    (subsetBox (S := S) hN E p : ℕ) = if (p : ℕ) ∈ E then 1 else 0 := by
  simp [subsetBox, apply_ite]

private theorem subsetBox_val {S E : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (hE : E ⊆ S) :
    boxVal (subsetBox (S := S) hN E) = ∏ p ∈ E, p := by
  classical
  rw [boxVal]
  simp_rw [subsetBox_apply, pow_ite, pow_one, pow_zero]
  rw [← prod_subtype S (fun _ => Iff.rfl) (fun p => if p ∈ E then p else 1), ← prod_filter,
    filter_mem_eq_inter, inter_eq_right.mpr hE]

private theorem subsetBox_weight {S E : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (hE : E ⊆ S) :
    boxWeight (subsetBox (S := S) hN E) = ∏ p ∈ E, recip p := by
  simp only [boxWeight_eq, subsetBox_val hN hE, one_div, Nat.cast_prod, prod_inv_distrib]

private theorem subsetBox_degree {S E : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (hE : E ⊆ S) :
    boxDegree (subsetBox (S := S) hN E) = E.card := by
  classical
  simp_rw [boxDegree, subsetBox_apply]
  rw [← sum_subtype S (fun _ => Iff.rfl) (fun p => if p ∈ E then 1 else 0), ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr hE]
  simp

private theorem sum_square_box {S : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (g : Box S N → ℝ) :
    (∑ e ∈ (univ : Finset (Box S N)).filter (fun e => ¬ boxRepeats e), g e) =
      ∑ E ∈ S.powerset, g (subsetBox hN E) := by
  classical
  symm
  refine sum_bij (fun E _ => subsetBox hN E) (fun E _ => ?_) (fun E hE F hF heq => ?_)
    (fun e he => ?_) (fun _ _ => rfl)
  · simp only [mem_filter, mem_univ, true_and, boxRepeats, not_exists, subsetBox_apply]
    intro p
    split_ifs <;> decide
  · ext p
    by_cases hp : p ∈ S
    · have h := congrArg (fun e : Box S N => (e ⟨p, hp⟩ : ℕ)) heq
      simp only [subsetBox_apply] at h
      by_cases h₁ : p ∈ E <;> by_cases h₂ : p ∈ F <;> simp_all
    · exact iff_of_false (fun h => hp (mem_powerset.1 hE h)) (fun h => hp (mem_powerset.1 hF h))
  · let E := S.filter (fun p => ∃ hp : p ∈ S, (e ⟨p, hp⟩ : ℕ) = 1)
    refine ⟨E, mem_powerset.2 (filter_subset _ _), ?_⟩
    funext p
    apply Fin.ext
    rw [subsetBox_apply]
    have hmem : (p : ℕ) ∈ E ↔ (e p : ℕ) = 1 := by simp [E, p.property]
    have hp : ¬ 2 ≤ (e p : ℕ) := fun hp => (mem_filter.1 he).2 ⟨p, hp⟩
    by_cases h : (p : ℕ) ∈ E
    · simp [h, hmem.1 h]
    · simp only [h, if_false]
      have := mt hmem.2 h
      omega

private theorem sum_square_pairs {S : Finset ℕ} {N : ℕ} (hN : 1 ≤ N)
    (g : ℕ × Box S N → ℝ) :
    (∑ a ∈ (boxPairs S N).filter (fun a => ¬ boxRepeats a.2), g a) =
      ∑ w ∈ coprimeSet S N, ∑ E ∈ S.powerset, g (w, subsetBox hN E) := by
  classical
  simp only [Finset.sum_filter, boxPairs, sum_product]
  refine sum_congr rfl fun w _ => ?_
  simpa only [Finset.sum_filter] using sum_square_box hN (fun e => g (w, e))

private theorem pair_omega {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {a : ℕ × Box S N} (ha : a ∈ boxPairs S N) :
    omegaTotal (pairVal a) = boxDegree a.2 + omegaOutside S (pairVal a) := by
  classical
  let n := pairVal a
  have hw := mem_filter.1 (mem_product.1 ha).1
  have hw0 : a.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.1 hw.1).1
  have hi : ∑ p ∈ n.primeFactors ∩ S, n.factorization p = ∑ p ∈ S, n.factorization p := by
    refine sum_subset inter_subset_right fun p hp hp' => ?_
    have h : p ∉ n.primeFactors := fun h => hp' (mem_inter.2 ⟨h, hp⟩)
    simpa only [Nat.support_factorization] using
      (Finsupp.notMem_support_iff (f := n.factorization)).1 (by simpa only [Nat.support_factorization])
  rw [omegaTotal, omegaOutside, ← sum_inter_add_sum_sdiff, hi, boxDegree,
    sum_subtype S (fun _ => Iff.rfl)]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  change (a.1 * boxVal a.2).factorization p = (a.2 p : ℕ)
  rw [Nat.factorization_mul hw0 (boxVal_pos hS _).ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hw.2 p p.property),
    boxFactor hS, dif_pos p.property, zero_add]

private theorem transfer_cast_mass (A : Finset ℕ) :
    (reciprocalMass A : ℝ) = ∑ n ∈ A, recip n := by
  simp [reciprocalMass]

private theorem transfer_max_le {r N : ℕ} {b : ℝ}
    (hb : ∀ A : Finset ℕ, Admissible r N A → (reciprocalMass A : ℝ) ≤ b) :
    maxMass r N ≤ b := by
  apply csSup_le
  · exact ⟨_, ∅, by simp [Admissible, representations], rfl⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hb A hA

private theorem exp_mul_smoothed_shift (r h : ℕ) (t : ℝ) :
    exp t * smoothedTuranShift r h t =
      ∑' j : ℕ, turanLim r (j + h) * t ^ j / (j.factorial : ℝ) := by
  simp only [smoothedTuranShift, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

private theorem transfer_upper_admissible {r N : ℕ} {A : Finset ℕ}
    (hr : 2 ≤ r) (hN : 1 ≤ N) (hA : Admissible r N A) :
    (reciprocalMass A : ℝ) ≤
      residueMass (middlePrimes N) N * exp (middleMass N) * smoothedTuran r (middleMass N) +
      residueMass (middlePrimes N) N * boxZ (middlePrimes N) N * middleSq N := by
  classical
  let S := middlePrimes N
  let R := residueMass S N
  let Z := boxZ S N
  let V := middleMass N
  let X := middleSq N
  let F (a : ℕ × Box S N) := if pairVal a ∈ A then recip (pairVal a) else 0
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ => middle_prime
  have hR : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  have htot : ∑ a ∈ boxPairs S N, F a = (reciprocalMass A : ℝ) := by
    rw [transfer_cast_mass, ← sum_box_filter_eq hS (fun n hn => mem_Icc.2 (hA.1 n hn)) recip, sum_filter]
  have hsplit := sum_filter_add_sum_filter_not (boxPairs S N) (fun a => boxRepeats a.2) F
  have hrep : (∑ a ∈ (boxPairs S N).filter (fun a => boxRepeats a.2), F a) ≤ R * Z * X := by
    calc
      _ ≤ ∑ a ∈ (boxPairs S N).filter (fun a => boxRepeats a.2), recip (pairVal a) :=
        sum_le_sum fun a _ => by by_cases h : pairVal a ∈ A <;> simp [F, h]
      _ ≤ R * (Z * X) := by
        rw [sum_pair_filter S N boxRepeats]
        exact mul_le_mul_of_nonneg_left (box_repeat_le N (S := S)) hR
      _ = _ := by ring
  have hsq : (∑ a ∈ (boxPairs S N).filter (fun a => ¬ boxRepeats a.2), F a) ≤
      R * (exp V * smoothedTuran r V) := by
    rw [sum_square_pairs hN]
    change _ ≤ R * (exp V * smoothedTuranShift r 0 V)
    rw [exp_mul_smoothed_shift]
    dsimp only [R, residueMass]
    rw [sum_mul]
    refine sum_le_sum fun w hw => ?_
    have he (E : Finset ℕ) (hE : E ∈ S.powerset) :
        F (w, subsetBox hN E) =
          recip w * (if w * (∏ p ∈ E, p) ∈ A then ∏ p ∈ E, recip p else 0) := by
      have h := mem_powerset.1 hE
      dsimp only [F]
      rw [show pairVal (w, subsetBox (S := S) hN E) = w * ∏ p ∈ E, p from
        congrArg (w * ·) (subsetBox_val hN h), mul_ite, mul_zero]
      split_ifs
      · simp [Nat.cast_mul, one_div, mul_inv_rev, mul_comm, Nat.cast_prod, prod_inv_distrib]
      · rfl
    apply (sum_congr rfl he).le.trans
    rw [← mul_sum, ← sum_filter]
    exact mul_le_mul_of_nonneg_left
      (symmetric_turan_upper hr hA S hS (mem_Icc.1 (mem_filter.1 hw).1).1) (by positivity)
  rw [htot] at hsplit
  linarith only [hsplit, hrep, hsq, show R * exp V * smoothedTuran r V =
    R * (exp V * smoothedTuran r V) by ring]

theorem maxMass_div_harmonic_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ r : ℕ, 2 ≤ r →
      maxMass r N / harmonicReal N ≤
        smoothedTuran r (middleMass N) + C / (Real.log (Real.log (N : ℝ))) ^ 8 := by
  obtain ⟨K, D, hK, hD, hbox⟩ := box_mass_approx
  refine ⟨K + 6 * D, by positivity, ?_⟩
  filter_upwards [hbox] with N ⟨hN, hL, hX, _, _, hB, _, hU⟩
  intro r hr
  let H := harmonicReal N
  let L := logScale N
  let Q := smoothedTuran r (middleMass N)
  let R := residueMass (middlePrimes N) N
  let B := R * boxZ (middlePrimes N) N
  let U := R * exp (middleMass N)
  let X := middleSq N
  have hH : 0 < H := (by norm_num : (0 : ℝ) < 1).trans_le (harmonic_ge_one (by omega))
  have hL1 : 1 ≤ L := by linarith
  have hL8 : 0 < L ^ 8 := by positivity
  have hV : 0 ≤ middleMass N := sum_nonneg fun _ _ => by positivity
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hX' : X ≤ D / L ^ 8 := hX.trans
    (div_le_div_of_nonneg_left hD.le hL8 (pow_le_pow_right₀ hL1 (by decide)))
  have hM : maxMass r N ≤ U * Q + B * X :=
    transfer_max_le fun A hA => transfer_upper_admissible hr (by omega) hA
  have hBX : B * X ≤ 2 * H * (D / L ^ 8) :=
    mul_le_mul hB hX' hX0 (by positivity)
  have hUQ : U * Q ≤ H * Q + H * ((K + 4 * D) / L ^ 8) := by
    have h := mul_le_mul_of_nonneg_right hU (smoothedTuran_nonneg r hV)
    change U * Q ≤ H * (1 + (K + 4 * D) / L ^ 8) * Q at h
    rw [mul_add, mul_one, add_mul] at h
    have ht : 0 ≤ H * ((K + 4 * D) / L ^ 8) := by positivity
    exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right ht (smoothedTuran_le_one r hV)))
  apply (div_le_iff₀ hH).2
  change _ ≤ (Q + (K + 6 * D) / L ^ 8) * H
  calc
    _ ≤ _ := hM
    _ ≤ (H * Q + H * ((K + 4 * D) / L ^ 8)) + 2 * H * (D / L ^ 8) := add_le_add hUQ hBX
    _ = _ := by ring

private theorem transfer_lower_square {r N h : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) :
    residueMass (middlePrimes N) N *
        (∑ E ∈ (middlePrimes N).powerset, (∏ p ∈ E, recip p) * turanLim r (E.card + h)) ≤
      maxMass r N + (residueMass (middlePrimes N) N * boxZ (middlePrimes N) N - harmonicReal N) +
        ∑ n ∈ (Icc 1 N).filter (fun n => h < omegaOutside (middlePrimes N) n), recip n := by
  classical
  let S := middlePrimes N
  let I := Icc 1 N
  let R := residueMass S N
  let B := R * boxZ S N
  let W := (Icc 1 N).filter (fun n => h < omegaOutside S n)
  let D := boxPairs S N
  let F (a : ℕ × Box S N) := recip (pairVal a) * turanLim r (boxDegree a.2 + h)
  let G (n : ℕ) := recip n * turanLim r (omegaTotal n)
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ => middle_prime
  have hF (a : ℕ × Box S N) : F a ≤ recip (pairVal a) :=
    mul_le_of_le_one_right (by positivity) (turanLim_le_one ..)
  have hG (n : ℕ) : 0 ≤ G n := mul_nonneg (by positivity) (turanLim_nonneg ..)
  have hsquare : (∑ a ∈ D.filter (fun a => ¬ boxRepeats a.2), F a) =
      R * ∑ E ∈ S.powerset, (∏ p ∈ E, recip p) * turanLim r (E.card + h) := by
    rw [sum_square_pairs hN]
    dsimp only [R, residueMass]
    rw [sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun E hE => ?_
    have h := mem_powerset.1 hE
    dsimp only [F]
    rw [pair_mass, subsetBox_weight hN h, subsetBox_degree hN h, mul_assoc]
  have hsplit :
      (∑ a ∈ D.filter (fun a => ¬ boxRepeats a.2), F a) ≤
      (∑ a ∈ D.filter (fun a => pairVal a ∈ I), G (pairVal a)) +
      (∑ a ∈ D.filter (fun a => ¬ pairVal a ∈ I), recip (pairVal a)) +
      ∑ a ∈ D.filter (fun a => pairVal a ∈ W), recip (pairVal a) := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    let n := pairVal a
    change (if ¬ boxRepeats a.2 then F a else 0) ≤
      ((if n ∈ I then G n else 0) + (if ¬ n ∈ I then recip n else 0)) +
        (if n ∈ W then recip n else 0)
    by_cases hn : n ∈ I
    · by_cases ht : h < omegaOutside S n
      · have ht' : n ∈ W := mem_filter.2 ⟨hn, ht⟩
        simp only [hn, ht', if_true, not_true_eq_false, if_false, add_zero]
        have hle : (if ¬ boxRepeats a.2 then F a else 0) ≤ recip n := by
          by_cases hrep : boxRepeats a.2
          · simp only [hrep, not_true_eq_false, if_false]; positivity
          · simpa only [hrep, not_false_eq_true, if_true] using hF a
        exact hle.trans (le_add_of_nonneg_left (hG n))
      · have ht' : n ∉ W := fun hw => ht (mem_filter.1 hw).2
        simp only [hn, ht', if_true, not_true_eq_false, if_false, add_zero]
        by_cases hrep : boxRepeats a.2
        · simpa only [hrep, not_true_eq_false, if_false] using hG n
        · simp only [hrep, not_false_eq_true, if_true]
          have hb : omegaTotal n ≤ boxDegree a.2 + h := by
            rw [pair_omega hS ha]
            exact Nat.add_le_add_left (Nat.le_of_not_gt ht) _
          exact mul_le_mul_of_nonneg_left (turanLim_antitone hr hb) (show 0 ≤ recip n by positivity)
    · have ht' : n ∉ W := fun hw => hn (mem_filter.1 hw).1
      simp only [hn, ht', if_true, not_false_eq_true, if_false, add_zero, zero_add]
      by_cases hrep : boxRepeats a.2
      · simp only [hrep, not_true_eq_false, if_false]; positivity
      · simpa only [hrep, not_false_eq_true, if_true] using hF a
  have hout : ∑ a ∈ D.filter (fun a => ¬ pairVal a ∈ I), recip (pairVal a) = B - harmonicReal N := by
    -- The whole box complement accounts for both ways a product can exceed the cutoff.
    have hsum := sum_filter_add_sum_filter_not D (fun a => pairVal a ∈ I) (fun a => recip (pairVal a))
    rw [sum_box_filter_eq hS (Subset.refl _) recip, sum_pair_mass] at hsum
    change harmonicReal N + _ = B at hsum
    linarith only [hsum]
  rw [hsquare, hout, sum_box_filter_eq hS (Subset.refl _) G,
    sum_box_filter_eq hS (filter_subset _ _) recip] at hsplit
  exact hsplit.trans (add_le_add (add_le_add (harmonic_turanLim_le_maxMass hr hN) le_rfl) le_rfl)

theorem smoothedTuranShift_le_maxMass_div_harmonic :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ∃ h : ℕ, (h : ℝ) ≤ C₁ * Real.log (Real.log (Real.log (N : ℝ))) ∧
          ∀ r : ℕ, 2 ≤ r →
            smoothedTuranShift r h (middleMass N) - C₂ / (Real.log (Real.log (N : ℝ))) ^ 8 ≤
              maxMass r N / harmonicReal N := by
  obtain ⟨C₁, hC₁, hout⟩ := outside_tail
  obtain ⟨K, D, hK, hD, hbox⟩ := box_mass_approx
  refine ⟨C₁, K + 2 + 3 * D, hC₁, by positivity, ?_⟩
  filter_upwards [hout, hbox, scale_pow_ge 8 (by decide) (K + 4 * D)] with N
    ⟨h, hh, htail⟩ ⟨hN, hL, hX, _, hB, _, hUlo, hUhi⟩ hscale
  refine ⟨h, hh, fun r hr => ?_⟩
  let H := harmonicReal N
  let L := logScale N
  let S := middlePrimes N
  let X := middleSq N
  let R := residueMass S N
  let B := R * boxZ S N
  let V := middleMass N
  let U := R * exp V
  let Q := smoothedTuranShift r h V
  have hL1 : 1 ≤ L := by linarith
  have hL8 : 0 < L ^ 8 := by positivity
  have hH : 0 < H := (by norm_num : (0 : ℝ) < 1).trans_le (harmonic_ge_one (by omega))
  have hR : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hX' : X ≤ D / L ^ 8 := hX.trans
    (div_le_div_of_nonneg_left hD.le hL8 (pow_le_pow_right₀ hL1 (by decide)))
  have hV : 0 ≤ V := sum_nonneg fun _ _ => by positivity
  have hU2 : U ≤ 2 * H := hUhi.trans (by
    have hle := mul_le_mul_of_nonneg_left ((div_le_one hL8).2 hscale) hH.le
    linarith only [hle])
  have hUX : U * (X / 2) ≤ H * (D / L ^ 8) := by
    have := mul_le_mul hU2 hX' hX0 (show 0 ≤ 2 * H by positivity)
    linarith only [this]
  have hUQ : H * Q ≤ U * Q + 2 * H * (D / L ^ 8) := by
    have hp := mul_le_mul_of_nonneg_right hUlo (smoothedTuranShift_nonneg r h hV)
    change H * (1 - 2 * X) * Q ≤ U * Q at hp
    have hq : (2 * H * X) * Q ≤ 2 * H * X :=
      mul_le_of_le_one_right (by positivity) (smoothedTuranShift_le_one r h hV)
    have hx := mul_le_mul_of_nonneg_left hX' (show 0 ≤ 2 * H by positivity)
    linarith only [hp, hq, hx]
  have hsq := transfer_lower_square (h := h) hr (by omega : 1 ≤ N)
  have hP := mul_le_mul_of_nonneg_left (symmetric_poisson_lower_half S r h) hR
  change R * (∑' j : ℕ, turanLim r (j + h) * V ^ j / (j.factorial : ℝ)) ≤
    R * ((∑ E ∈ S.powerset, (∏ p ∈ E, recip p) * turanLim r (E.card + h)) +
      (X / 2) * exp V) at hP
  rw [← exp_mul_smoothed_shift, ← mul_assoc, mul_add] at hP
  change U * Q ≤ _ at hP
  change B ≤ H * (1 + K / L ^ 8) at hB
  change _ ≤ H * (2 / L ^ 8) at htail
  change _ ≤ maxMass r N + (B - H) + _ at hsq
  apply (le_div_iff₀ hH).2
  change (Q - (K + 2 + 3 * D) / L ^ 8) * H ≤ maxMass r N
  rw [add_div, add_div, show 3 * D / L ^ 8 = 3 * (D / L ^ 8) by ring]
  have he : R * ((X / 2) * exp V) = U * (X / 2) := by dsimp [U]; ring
  rw [he] at hP
  linarith only [hUQ, hUX, hsq, hP, hB, htail]

end
end Erdos538
