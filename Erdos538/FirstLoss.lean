import Erdos538.Defs
import Erdos538.Mertens

namespace Erdos538

open Finset

noncomputable def firstLossThreshold (r : ℕ) : ℕ := ∏ i ∈ Icc 1 r, Nat.nth Nat.Prime i

private theorem nthPrime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem mem_rep {A : Finset ℕ} {m p a : ℕ} :
    (p, a) ∈ representations A m ↔ p ≤ m ∧ a ∈ A ∧ p.Prime ∧ m = p * a := by
  simp [representations, and_assoc]

private theorem mass_cast (A : Finset ℕ) :
    (reciprocalMass A : ℝ) = ∑ a ∈ A, (1 : ℝ) / a := by
  simp [reciprocalMass]

private theorem mass_le {A B : Finset ℕ} (h : A ⊆ B) :
    (reciprocalMass A : ℝ) ≤ reciprocalMass B := by
  simp only [mass_cast]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private theorem max_le {r N : ℕ} {b : ℝ}
    (h : ∀ A, Admissible r N A → (reciprocalMass A : ℝ) ≤ b) : maxMass r N ≤ b :=
  csSup_le ⟨0, ∅, by simp [Admissible, representations], by simp [reciprocalMass]⟩
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

private theorem mass_le_max {r N : ℕ} {A : Finset ℕ} (hA : Admissible r N A) :
    (reciprocalMass A : ℝ) ≤ maxMass r N :=
  le_csSup ⟨harmonicReal N, by
    rintro _ ⟨B, hB, rfl⟩
    simpa [mass_cast, harmonicReal] using
      (mass_le (B := Icc 1 N) fun b hb => mem_Icc.2 (hB.1 b hb))⟩ ⟨A, hA, rfl⟩

private theorem interval_admissible {r N : ℕ} (hN : N < firstLossThreshold r) :
    Admissible r N (Icc 1 N) := by
  refine ⟨fun _ => mem_Icc.1, fun m => ?_⟩
  by_contra! h
  let R := representations (Icc 1 N) m
  let P := R.image Prod.fst
  have hcard : P.card = R.card := by
    apply card_image_of_injOn
    rintro ⟨p, a⟩ ha ⟨q, b⟩ hb (hp : p = q)
    subst q
    have ha' := mem_rep.1 ha
    have hb' := mem_rep.1 hb
    have hab := Nat.eq_of_mul_eq_mul_left ha'.2.2.1.pos (ha'.2.2.2.symm.trans hb'.2.2.2)
    simp [hab]
  have hsize : r < P.card := hcard.symm ▸ h
  let q (i : ℕ) := if hi : i < P.card then P.orderEmbOfFin rfl ⟨i, hi⟩ else 0
  have hq (i : ℕ) (hi : i < P.card) := mem_image.1
    (show q i ∈ P by simp [q, hi])
  have hmono {i j : ℕ} (hij : i < j) (hj : j < P.card) : q i < q j := by
    simp only [q, dif_pos (hij.trans hj), dif_pos hj]
    exact (P.orderEmbOfFin rfl).strictMono (show (⟨i, hij.trans hj⟩ : Fin P.card) < ⟨j, hj⟩ from hij)
  have hprime (i : ℕ) (hi : i < P.card) :
      ∃ a ∈ Icc 1 N, (q i).Prime ∧ m = q i * a := by
    obtain ⟨⟨p, a⟩, hp, (he : p = q i)⟩ := hq i hi
    subst p
    exact ⟨a, (mem_rep.1 hp).2⟩
  have hindex (i : ℕ) (hi : i < P.card) : Nat.nth Nat.Prime i ≤ q i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have ⟨_, _, hp, _⟩ := hprime i hi
      exact (Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime i).2
        ⟨hp, fun k hk => (ih k hk (hk.trans hi)).trans_lt (hmono hk hi)⟩
  obtain ⟨a, ha, hp, hm⟩ := hprime 0 (Nat.zero_le r |>.trans_lt hsize)
  have ha0 : 0 < a := (mem_Icc.1 ha).1
  have hsub : (Icc 1 r).image q ⊆ a.primeFactors := by
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp'
    have hi' := (mem_Icc.1 hi).2.trans_lt hsize
    obtain ⟨b, _, hqi, hmb⟩ := hprime i hi'
    have hne : q i ≠ q 0 := (hmono (mem_Icc.1 hi).1 hi').ne'
    refine Nat.mem_primeFactors.2 ⟨hqi, ?_, ha0.ne'⟩
    apply (hqi.dvd_mul.mp (show q i ∣ q 0 * a by rw [← hm, hmb]; exact dvd_mul_right ..)).resolve_left
    exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqi hp).1 hd)
  have hqinj : Set.InjOn q (Icc 1 r : Finset ℕ) :=
    (show StrictMonoOn q (Icc 1 r : Finset ℕ) from fun _ _ _ hj hij =>
      hmono hij ((mem_Icc.1 hj).2.trans_lt hsize)).injOn
  have hd := (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd a)
  rw [prod_image hqinj] at hd
  exact (not_le_of_gt hN) (calc
    firstLossThreshold r ≤ ∏ i ∈ Icc 1 r, q i :=
      prod_le_prod' fun i hi => hindex i ((mem_Icc.1 hi).2.trans_lt hsize)
    _ ≤ a := Nat.le_of_dvd ha0 hd
    _ ≤ N := (mem_Icc.1 ha).2)

private theorem threshold_not_admissible (r : ℕ) :
    ¬ Admissible r (firstLossThreshold r) (Icc 1 (firstLossThreshold r)) := by
  let T := firstLossThreshold r
  let m := 2 * T
  have hT : 0 < T := prod_pos fun i _ => (nthPrime i).pos
  have hm : 0 < m := by omega
  have hprod : ∏ i ∈ Icc 0 r, Nat.nth Nat.Prime i = m := by
    have he : Icc 0 r = insert 0 (Icc 1 r) := by ext i; simp; omega
    rw [he, prod_insert (by simp), Nat.nth_prime_zero_eq_two]
    rfl
  let f (i : ℕ) := (Nat.nth Nat.Prime i, m / Nat.nth Nat.Prime i)
  have hf : (Icc 0 r).image f ⊆ representations (Icc 1 T) m := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    let p := Nat.nth Nat.Prime i
    have hp : p.Prime := nthPrime i
    have hd : p ∣ m := hprod ▸ dvd_prod_of_mem _ hi
    have he : p * (m / p) = m := Nat.mul_div_cancel' hd
    have hx : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
    have hu : m / p ≤ T := by
      have := Nat.mul_le_mul_right (m / p) hp.two_le
      omega
    exact mem_rep.2 ⟨Nat.le_of_dvd hm hd, mem_Icc.2 ⟨hx, hu⟩, hp, he.symm⟩
  have he : ((Icc 0 r).image f).card = r + 1 := by
    rw [card_image_of_injective _ (fun i j h =>
      (Nat.nth_injective Nat.infinite_setOfPred_prime) (congrArg Prod.fst h))]
    simp
  intro h
  have hc := (card_le_card hf).trans (h.2 m)
  omega

theorem maxMass_eq_harmonic_of_lt_firstLossThreshold {r N : ℕ} (_hr : 2 ≤ r)
    (hN : N < firstLossThreshold r) : maxMass r N = harmonicReal N := by
  apply le_antisymm
  · exact max_le fun A hA => by
      simpa [mass_cast, harmonicReal] using (mass_le (B := Icc 1 N) fun a ha =>
        mem_Icc.2 (hA.1 a ha))
  · simpa [mass_cast, harmonicReal] using mass_le_max (interval_admissible hN)

theorem maxMass_firstLossThreshold {r : ℕ} (_hr : 2 ≤ r) :
    maxMass r (firstLossThreshold r) = harmonicReal (firstLossThreshold r - 1) := by
  let T := firstLossThreshold r
  have hT : 0 < T := prod_pos fun i _ => (nthPrime i).pos
  have hsplit : insert T (Icc 1 (T - 1)) = Icc 1 T := by
    ext a
    simp
    omega
  apply le_antisymm
  · apply max_le
    intro A hA
    have hsub : A ⊆ Icc 1 T := fun a ha => mem_Icc.2 (hA.1 a ha)
    have hne : A ≠ Icc 1 T := fun he => threshold_not_admissible r (he ▸ hA)
    obtain ⟨a, ha, hna⟩ := not_subset.1 (fun hh => hne (Subset.antisymm hsub hh))
    have h := mass_le (B := (Icc 1 T).erase a) (fun b hb =>
      mem_erase.2 ⟨fun he => hna (he ▸ hb), hsub hb⟩)
    simp only [mass_cast] at h ⊢
    rw [sum_erase_eq_sub (f := fun b : ℕ => (1 : ℝ) / b) ha,
      ← hsplit, sum_insert (by simp; omega)] at h
    have hle : (1 : ℝ) / T ≤ 1 / a :=
      one_div_le_one_div_of_le (by exact_mod_cast (mem_Icc.1 ha).1)
        (by exact_mod_cast (mem_Icc.1 ha).2)
    unfold harmonicReal
    linarith
  · have h := interval_admissible (r := r) (N := T - 1) (by omega)
    have h' : Admissible r T (Icc 1 (T - 1)) :=
      ⟨fun a ha => ⟨(h.1 a ha).1, (h.1 a ha).2.trans (Nat.sub_le ..)⟩, h.2⟩
    simpa [mass_cast, harmonicReal] using mass_le_max h'

theorem firstLossThreshold_two : firstLossThreshold 2 = 15 := by
  rw [firstLossThreshold, prod_Icc_succ_top (by decide : 1 ≤ 1 + 1)]
  norm_num [Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

theorem firstLossThreshold_three : firstLossThreshold 3 = 105 := by
  rw [firstLossThreshold, prod_Icc_succ_top (by decide : 1 ≤ 2 + 1), ← firstLossThreshold,
    firstLossThreshold_two, Nat.nth_prime_three_eq_seven]
  decide

theorem firstLossThreshold_four : firstLossThreshold 4 = 1155 := by
  rw [firstLossThreshold, prod_Icc_succ_top (by decide : 1 ≤ 3 + 1), ← firstLossThreshold,
    firstLossThreshold_three, Nat.nth_prime_four_eq_eleven]
  decide

theorem maxMass_two_fifteen : maxMass 2 15 = harmonicReal 14 := by
  simpa only [firstLossThreshold_two] using maxMass_firstLossThreshold (le_refl 2)

end Erdos538
