import Erdos538.Defs

open Finset

namespace Erdos538

/-! ### Finite densities and limits -/

private def admissibleFamilies (r j m : ℕ) : Finset (Finset (Finset (Fin m))) :=
  univ.filter (IsSimplexAdmissible r j m)

private theorem mem_admissibleFamilies {r j m : ℕ} {H : Finset (Finset (Fin m))} :
    H ∈ admissibleFamilies r j m ↔ IsSimplexAdmissible r j m H := by
  simp [admissibleFamilies]

private theorem finite_eq_div (r j m : ℕ) :
    (turanDensityFinite r j m : ℝ) =
      (((admissibleFamilies r j m).sup card : ℕ) : ℝ) / (m.choose j : ℝ) := by
  simp [turanDensityFinite, admissibleFamilies]

private theorem choose_pos_real {j m : ℕ} (hm : j ≤ m) : (0 : ℝ) < m.choose j := by
  exact_mod_cast Nat.choose_pos hm

theorem card_le_turanDensityFinite_mul {r j m : ℕ} {H : Finset (Finset (Fin m))}
    (hH : IsSimplexAdmissible r j m H) (hm : j ≤ m) :
    (H.card : ℝ) ≤ (turanDensityFinite r j m : ℝ) * (Nat.choose m j : ℝ) := by
  rw [finite_eq_div, div_mul_cancel₀ _ (choose_pos_real hm).ne']
  exact_mod_cast le_sup (f := card) (mem_admissibleFamilies.mpr hH)

theorem exists_simplexAdmissible_attainer (r j m : ℕ) :
    ∃ H : Finset (Finset (Fin m)), IsSimplexAdmissible r j m H ∧
      (H.card : ℝ) = (turanDensityFinite r j m : ℝ) * (Nat.choose m j : ℝ) := by
  have he : IsSimplexAdmissible r j m ∅ := by simp [IsSimplexAdmissible]
  by_cases hm : j ≤ m
  · obtain ⟨H, hH, hc⟩ := (admissibleFamilies r j m).exists_mem_eq_sup
      ⟨∅, mem_admissibleFamilies.mpr he⟩ card
    exact ⟨H, mem_admissibleFamilies.mp hH, by
      rw [finite_eq_div, div_mul_cancel₀ _ (choose_pos_real hm).ne', hc]⟩
  · exact ⟨∅, he, by simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]⟩

theorem turanDensityFinite_nonneg (r j m : ℕ) : 0 ≤ (turanDensityFinite r j m : ℝ) := by
  rw [finite_eq_div]
  positivity

theorem turanDensityFinite_le_one (r j m : ℕ) : (turanDensityFinite r j m : ℝ) ≤ 1 := by
  rw [finite_eq_div]
  by_cases hm : j ≤ m
  · apply (div_le_one (choose_pos_real hm)).2
    exact_mod_cast (show (admissibleFamilies r j m).sup card ≤ m.choose j by
      apply Finset.sup_le
      intro H hH
      simpa using card_le_card (show H ⊆ (univ : Finset (Fin m)).powersetCard j from
        fun e he ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_admissibleFamilies.mp hH).1 e he⟩))
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]

theorem cCoeff_nonneg (r j : ℕ) : 0 ≤ (cCoeff r j : ℝ) := by
  unfold cCoeff
  split
  · norm_num
  · exact turanDensityFinite_nonneg r j (j ^ 3)

theorem cCoeff_le_one (r j : ℕ) : (cCoeff r j : ℝ) ≤ 1 := by
  unfold cCoeff
  split
  · norm_num
  · exact turanDensityFinite_le_one r j (j ^ 3)

private theorem bound_avoiding_vertex {r j m : ℕ} (hm : j ≤ m) (x : Fin (m + 1))
    (H : Finset (Finset (Fin (m + 1)))) (hH : ∀ e ∈ H, e.card = j ∧ x ∉ e)
    (hT : ∀ T : Finset (Fin (m + 1)), T.card = j + 1 → x ∉ T →
      (H.filter (· ⊆ T)).card ≤ r) :
    (H.card : ℝ) ≤ (turanDensityFinite r j m : ℝ) * (m.choose j : ℝ) := by
  let f := x.succAboveEmb
  let G := univ.filter fun e : Finset (Fin m) ↦ e.map f ∈ H
  have hmap : ∀ T : Finset (Fin m), x ∉ T.map f := by
    intro T ht
    obtain ⟨i, _, hi⟩ := mem_map.mp ht
    exact Fin.succAbove_ne x i hi
  have hG : G.map (mapEmbedding f).toEmbedding = H := by
    ext e
    rw [mem_map]
    change (∃ a ∈ G, a.map f = e) ↔ e ∈ H
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact (mem_filter.mp ha).2
    · have hsub : e ⊆ univ.map f := by
        intro i hi
        have hi' : i ∈ Set.range f := by
          simpa [f, Fin.range_succAbove] using (show i ≠ x from fun h ↦ (hH e he).2 (h ▸ hi))
        simpa [mem_map] using hi'
      obtain ⟨a, _, rfl⟩ := subset_map_iff.mp hsub
      exact ⟨a, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  have hadm : IsSimplexAdmissible r j m G := by
    refine ⟨fun e he ↦ ?_, fun T hTc ↦ ?_⟩
    · simpa using (hH (e.map f) (mem_filter.mp he).2).1
    · refine (card_le_card_of_injOn (t := H.filter (· ⊆ T.map f))
        (map f) ?_ (map_injective f).injOn).trans ?_
      · intro e he
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).2,
          map_subset_map.mpr (mem_filter.mp he).2⟩
      · exact hT (T.map f) (by simpa) (hmap T)
  have hc := congrArg card hG
  rw [card_map] at hc
  simpa only [hc] using card_le_turanDensityFinite_mul hadm hm

private theorem sum_surviving {α : Type*} [Fintype α] [DecidableEq α] (j : ℕ)
    (H : Finset (Finset α)) (hH : ∀ e ∈ H, e.card = j) :
    (∑ x : α, (H.filter (x ∉ ·)).card) = H.card * (Fintype.card α - j) := by
  change (∑ x : α, #(H.bipartiteBelow (fun e x ↦ x ∉ e) x)) = _
  rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  simp only [bipartiteAbove]
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun e he ↦ by
    have hcomp : univ.filter (· ∉ e) = eᶜ := by ext x; simp
    rw [hcomp, card_compl, hH e he]

private theorem finite_antitone_step (r j m : ℕ) (hm : j ≤ m) :
    (turanDensityFinite r j (m + 1) : ℝ) ≤ (turanDensityFinite r j m : ℝ) := by
  obtain ⟨H, hH, hc⟩ := exists_simplexAdmissible_attainer r j (m + 1)
  have hbound (x : Fin (m + 1)) :
      ((H.filter (x ∉ ·)).card : ℝ) ≤
        (turanDensityFinite r j m : ℝ) * (m.choose j : ℝ) := by
    apply bound_avoiding_vertex hm x
    · intro e he
      exact ⟨hH.1 e (mem_filter.mp he).1, (mem_filter.mp he).2⟩
    · intro T hTc _
      exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hH.2 T hTc)
  have hs := sum_le_sum (s := (univ : Finset (Fin (m + 1)))) fun x _ ↦ hbound x
  rw [← Nat.cast_sum, sum_surviving j H hH.1, Nat.cast_mul, hc, sum_const, nsmul_eq_mul] at hs
  simp only [card_univ, Fintype.card_fin] at hs
  have hchoose : (m.choose j : ℝ) * ((m + 1 : ℕ) : ℝ) =
      ((m + 1).choose j : ℝ) * ((m + 1 - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq m j
  apply le_of_mul_le_mul_right _
    (mul_pos (choose_pos_real hm) (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity))
  rw [mul_assoc, ← hchoose] at hs
  convert hs using 1; ac_rfl

theorem turanDensityFinite_antitone (r j : ℕ) {m₁ m₂ : ℕ} (hj : j ≤ m₁) (hm : m₁ ≤ m₂) :
    (turanDensityFinite r j m₂ : ℝ) ≤ (turanDensityFinite r j m₁ : ℝ) := by
  induction m₂, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (finite_antitone_step r j m (hj.trans hm)).trans ih

noncomputable def turanLim (r j : ℕ) : ℝ :=
  ⨅ m : {m : ℕ // j ≤ m}, (turanDensityFinite r j m : ℝ)

private theorem finite_bddBelow (r j : ℕ) :
    BddBelow (Set.range fun m : {m : ℕ // j ≤ m} ↦ (turanDensityFinite r j m : ℝ)) :=
  ⟨0, by rintro _ ⟨m, rfl⟩; exact turanDensityFinite_nonneg r j m⟩

theorem turanLim_le_finite (r j m : ℕ) (hm : j ≤ m) :
    turanLim r j ≤ (turanDensityFinite r j m : ℝ) :=
  ciInf_le (finite_bddBelow r j) ⟨m, hm⟩

private theorem le_turanLim {r j : ℕ} {a : ℝ}
    (h : ∀ m : ℕ, j ≤ m → a ≤ (turanDensityFinite r j m : ℝ)) : a ≤ turanLim r j := by
  let : Nonempty {m : ℕ // j ≤ m} := ⟨⟨j, le_rfl⟩⟩
  exact le_ciInf fun m ↦ h m m.2

theorem turanLim_nonneg (r j : ℕ) : 0 ≤ turanLim r j :=
  le_turanLim fun m _ ↦ turanDensityFinite_nonneg r j m

theorem turanLim_le_one (r j : ℕ) : turanLim r j ≤ 1 :=
  (turanLim_le_finite r j j le_rfl).trans (turanDensityFinite_le_one r j j)

private theorem turanLim_eq_one {r j : ℕ} (hr : j + 1 ≤ r) : turanLim r j = 1 := by
  apply le_antisymm (turanLim_le_one r j)
  apply le_turanLim
  intro m hm
  let B := (univ : Finset (Fin m)).powersetCard j
  have hB : IsSimplexAdmissible r j m B := by
    refine ⟨fun e he ↦ (mem_powersetCard.mp he).2, fun T hT ↦ ?_⟩
    have hsub : B.filter (· ⊆ T) ⊆ T.powersetCard j := fun e he ↦
      mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_powersetCard.mp (mem_filter.mp he).1).2⟩
    apply (card_le_card hsub).trans
    simpa [hT, Nat.choose_succ_self_right] using hr
  have h := card_le_turanDensityFinite_mul hB hm
  apply le_of_mul_le_mul_right _ (choose_pos_real hm)
  simpa [B] using h

theorem turanLim_zero {r : ℕ} (hr : 1 ≤ r) : turanLim r 0 = 1 :=
  turanLim_eq_one hr

theorem turanLim_one {r : ℕ} (hr : 2 ≤ r) : turanLim r 1 = 1 :=
  turanLim_eq_one hr

private theorem finite_link_step (r j m : ℕ) (hm : j ≤ m) :
    (turanDensityFinite r (j + 1) (m + 1) : ℝ) ≤ (turanDensityFinite r j m : ℝ) := by
  obtain ⟨H, hH, hc⟩ := exists_simplexAdmissible_attainer r (j + 1) (m + 1)
  have hbound (x : Fin (m + 1)) :
      ((H.filter (x ∈ ·)).card : ℝ) ≤ (turanDensityFinite r j m : ℝ) * (m.choose j : ℝ) := by
    let K := H.filter (x ∈ ·)
    let L := K.image (·.erase x)
    have hinj : Set.InjOn (·.erase x) (K : Set (Finset (Fin (m + 1)))) := by
      intro e he f hf h
      have he' := (mem_filter.mp (mem_coe.mp he)).2
      have hf' := (mem_filter.mp (mem_coe.mp hf)).2
      simpa [insert_erase he', insert_erase hf'] using congrArg (insert x) h
    rw [← card_image_of_injOn hinj]
    apply bound_avoiding_vertex hm x L
    · intro e he
      obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      obtain ⟨hfH, hxf⟩ := mem_filter.mp hf
      simp [card_erase_of_mem hxf, hH.1 f hfH]
    · intro T hTc hxT
      refine (card_le_card_of_injOn (insert x) ?_ ?_).trans
        (hH.2 (insert x T) (by simp [card_insert_of_notMem hxT, hTc]))
      · intro e he
        obtain ⟨heL, heT⟩ := mem_filter.mp (mem_coe.mp he)
        obtain ⟨f, hf, rfl⟩ := mem_image.mp heL
        rw [insert_erase (mem_filter.mp hf).2]
        exact mem_filter.mpr ⟨(mem_filter.mp hf).1, by
          rw [← insert_erase (mem_filter.mp hf).2]
          exact insert_subset_insert x heT⟩
      · intro e he f hf h
        have hne : ∀ a ∈ L.filter (· ⊆ T), x ∉ a := fun a ha hx ↦ hxT ((mem_filter.mp ha).2 hx)
        simpa [erase_insert (hne e he), erase_insert (hne f hf)] using congrArg (·.erase x) h
  have hs := sum_le_sum (s := (univ : Finset (Fin (m + 1)))) fun x _ ↦ hbound x
  have hsum : (∑ x : Fin (m + 1), (H.filter (x ∈ ·)).card) = H.card * (j + 1) := by
    change (∑ x : Fin (m + 1), #(H.bipartiteBelow (fun e x ↦ x ∈ e) x)) = _
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    simp only [bipartiteAbove, filter_mem_eq_inter, univ_inter]
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl hH.1
  rw [← Nat.cast_sum, hsum, Nat.cast_mul, hc, sum_const, nsmul_eq_mul] at hs
  simp only [card_univ, Fintype.card_fin] at hs
  have hchoose : (m.choose j : ℝ) * ((m + 1 : ℕ) : ℝ) =
      ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m.choose j * (m + 1) = _ by
      rw [Nat.mul_comm]; exact Nat.add_one_mul_choose_eq m j)
  apply le_of_mul_le_mul_right _
    (mul_pos (choose_pos_real hm) (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity))
  rw [mul_assoc, ← hchoose] at hs
  convert hs using 1; ac_rfl

theorem turanLim_antitone {r : ℕ} (hr : 2 ≤ r) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    turanLim r j₂ ≤ turanLim r j₁ := by
  have _ := hr
  induction j₂, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans (le_turanLim fun m hm ↦ ?_) ih
    exact (turanLim_le_finite r (j + 1) (m + 1) (Nat.succ_le_succ hm)).trans
      (finite_link_step r j m hm)

theorem turanLim_le_div {r j : ℕ} (hj : 1 ≤ j) :
    turanLim r j ≤ (r : ℝ) / ((j : ℝ) + 1) := by
  refine (turanLim_le_finite r j (j + 1) (Nat.le_succ j)).trans ?_
  obtain ⟨H, hH, hc⟩ := exists_simplexAdmissible_attainer r j (j + 1)
  have h := hH.2 univ (by simp)
  simp at h
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  apply (le_div_iff₀ (by linarith : 0 < (j : ℝ) + 1)).2
  rw [Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one] at hc
  rw [← hc]
  exact_mod_cast h

/-! ### Independent labels and weighted transfer -/

private theorem exists_erase_eq {ι : Type*} [DecidableEq ι] {e T : Finset ι}
    (he : e ⊆ T) (hc : e.card + 1 = T.card) : ∃ v ∈ T, T.erase v = e := by
  obtain ⟨v, hv, rfl⟩ := exists_eq_insert_iff.mpr ⟨he, hc⟩
  exact ⟨v, mem_insert_self _ _, erase_insert hv⟩

private theorem card_injective_faces_le_two {ι α : Type*} [DecidableEq ι]
    {L : ι → α} {T : Finset ι} {K : Finset (Finset ι)} (hL : ¬ Set.InjOn L T)
    (hK : ∀ e ∈ K, e ⊆ T ∧ e.card + 1 = T.card ∧ Set.InjOn L e) : K.card ≤ 2 := by
  classical
  obtain ⟨x, hx, y, hy, hxy, hne⟩ : ∃ x ∈ T, ∃ y ∈ T, L x = L y ∧ x ≠ y := by
    simpa [Set.InjOn, not_forall, Classical.not_imp] using hL
  have hsub : K ⊆ {T.erase x, T.erase y} := by
    intro e he
    obtain ⟨hs, hc, hi⟩ := hK e he
    obtain ⟨v, _, rfl⟩ := exists_erase_eq hs hc
    by_cases hvx : v = x
    · simp [hvx]
    by_cases hvy : v = y
    · simp [hvy]
    exact (hne (hi (mem_erase.mpr ⟨Ne.symm hvx, hx⟩) (mem_erase.mpr ⟨Ne.symm hvy, hy⟩) hxy)).elim
  exact (card_le_card hsub).trans (by simpa using card_insert_le (T.erase x) {T.erase y})

open scoped Classical in
private theorem labeled_admissible {α : Type*} [DecidableEq α] {r j m : ℕ} (hr : 2 ≤ r)
    (S : Finset α) (E : Finset (Finset α))
    (hE : ∀ T : Finset α, T ⊆ S → T.card = j + 1 → (E.filter (· ⊆ T)).card ≤ r)
    (L : Fin m → α) (hL : ∀ x, L x ∈ S) :
    IsSimplexAdmissible r j m ((univ.powersetCard j).filter
      (fun e : Finset (Fin m) ↦ Set.InjOn L e ∧ e.image L ∈ E)) := by
  classical
  let H := (univ.powersetCard j : Finset (Finset (Fin m))).filter
    (fun e : Finset (Fin m) ↦ Set.InjOn L e ∧ e.image L ∈ E)
  have hH : ∀ e : Finset (Fin m), e ∈ H → e.card = j ∧ Set.InjOn L e ∧ e.image L ∈ E := fun e he ↦
    ⟨(mem_powersetCard.mp (mem_filter.mp he).1).2, (mem_filter.mp he).2⟩
  refine ⟨fun e he ↦ (hH e he).1, fun T hT ↦ ?_⟩
  by_cases hi : Set.InjOn L T
  · refine (card_le_card_of_injOn (t := E.filter (· ⊆ T.image L)) (image L) ?_ ?_).trans
      (hE _ (image_subset_iff.mpr fun x _ ↦ hL x) (by rwa [card_image_of_injOn hi]))
    · intro e he
      exact mem_filter.mpr ⟨(hH e (mem_filter.mp he).1).2.2, image_subset_image (mem_filter.mp he).2⟩
    · intro e he f hf hef
      exact (image_eq_image_iff_of_injOn hi (mem_filter.mp he).2 (mem_filter.mp hf).2).mp hef
  · refine (card_injective_faces_le_two hi fun e he ↦ ?_).trans hr
    obtain ⟨heH, heT⟩ := mem_filter.mp he
    exact ⟨heT, by rw [(hH e heH).1, hT], (hH e heH).2.1⟩

private theorem sum_labels_restrict {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (e : Finset ι) (S : Finset α) (q : α → ℝ) (hq : ∑ x ∈ S, q x = 1)
    (g : (e → α) → ℝ) :
    (∑ L ∈ Fintype.piFinset (fun _ : ι ↦ S), (∏ v, q (L v)) * g (fun v ↦ L v)) =
      ∑ f ∈ Fintype.piFinset (fun _ : e ↦ S), (∏ v, q (f v)) * g f := by
  classical
  let R := Equiv.piEquivPiSubtypeProd (· ∈ e) (fun _ ↦ α)
  let U := Fintype.piFinset (fun _ : e ↦ S)
  let V := Fintype.piFinset (fun _ : {x : ι // x ∉ e} ↦ S)
  have hV : (∑ f ∈ V, ∏ v, q (f v)) = 1 := by
    simp [V, sum_prod_piFinset, hq]
  calc
    _ = ∑ p ∈ U ×ˢ V, ((∏ v, q (p.1 v)) * g p.1) * (∏ v, q (p.2 v)) := by
      refine sum_equiv R ?_ (fun L _ ↦ ?_)
      · intro L
        simp only [U, V, R, Fintype.mem_piFinset, mem_product,
          Equiv.piEquivPiSubtypeProd_apply, Subtype.forall]
        exact ⟨fun h ↦ ⟨fun x _ ↦ h x, fun x _ ↦ h x⟩,
          fun ⟨h₁, h₂⟩ x ↦ if hx : x ∈ e then h₁ x hx else h₂ x hx⟩
      · let a := ∏ v : e, q (L v)
        let b := ∏ v : {x : ι // x ∉ e}, q (L v)
        have hsplit : a * b = ∏ v, q (L v) := by
          dsimp only [a, b]
          convert Fintype.prod_subtype_mul_prod_subtype (· ∈ e) (fun v ↦ q (L v)) using 2
          all_goals congr!
        change (∏ v, q (L v)) * g (fun v : e ↦ L v) = (a * g (fun v : e ↦ L v)) * b
        rw [← hsplit]
        exact mul_right_comm _ _ _
    _ = _ := by
      rw [sum_product]
      exact sum_congr rfl fun f _ ↦ by
        change (∑ y ∈ V, ((∏ v, q (f v)) * g f) * (∏ v, q (y v))) = _
        rw [← mul_sum, hV, mul_one]

private theorem sum_label_bijections {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (e : Finset ι) (a S : Finset α) (hcard : e.card = a.card) (ha : a ⊆ S) (q : α → ℝ) :
    (∑ f ∈ (Fintype.piFinset (fun _ : e ↦ S)).filter
      (fun f ↦ Function.Injective f ∧ univ.image f = a), ∏ v, q (f v)) =
      (e.card.factorial : ℝ) * ∏ x ∈ a, q x := by
  classical
  let U := (Fintype.piFinset (fun _ : e ↦ S)).filter
    (fun f ↦ Function.Injective f ∧ univ.image f = a)
  let F (k : e ≃ a) (v : e) : α := (k v).1
  have hF (k : e ≃ a) : univ.image (F k) = a := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro hx
      obtain ⟨v, _, rfl⟩ := mem_image.mp hx
      exact (k v).2
    · obtain ⟨v, hv⟩ := k.surjective ⟨x, hx⟩
      exact mem_image.mpr ⟨v, mem_univ _, congrArg Subtype.val hv⟩
  have hcount : Fintype.card (e ≃ a) = e.card.factorial := by
    let k : e ≃ a := Fintype.equivOfCardEq (by simpa using hcard)
    rw [Fintype.card_equiv k, Fintype.card_coe]
  change (∑ f ∈ U, ∏ v, q (f v)) = _
  rw [← hcount, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  symm
  refine sum_bij (fun k _ ↦ F k) ?_ ?_ ?_ ?_
  · intro k _
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun v ↦ ha (k v).2,
      (Subtype.val_injective.comp k.injective), hF k⟩
  · intro k _ l _ h
    ext v
    exact congrFun h v
  · intro f hf
    obtain ⟨_, hi, hf⟩ := mem_filter.mp hf
    let f' (v : e) : a := ⟨f v, by rw [← hf]; exact mem_image_of_mem f (mem_univ v)⟩
    have hb : Function.Bijective f' := by
      refine ⟨fun v w h ↦ hi (congrArg Subtype.val h), fun x ↦ ?_⟩
      have hx : x.1 ∈ univ.image f := by rw [hf]; exact x.2
      obtain ⟨v, _, hv⟩ := mem_image.mp hx
      exact ⟨v, Subtype.ext hv⟩
    exact ⟨Equiv.ofBijective f' hb, mem_univ _, rfl⟩
  · intro k _
    rw [← prod_coe_sort]
    exact (Fintype.prod_equiv k _ _ fun _ ↦ rfl).symm

private theorem sum_label_event {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (e : Finset ι) (S : Finset α) (q : α → ℝ) (hq : ∑ x ∈ S, q x = 1)
    (E : Finset (Finset α)) (hE : ∀ a ∈ E, a ⊆ S ∧ a.card = e.card) :
    (∑ L ∈ Fintype.piFinset (fun _ : ι ↦ S), (∏ v, q (L v)) *
      (if Set.InjOn L e ∧ e.image L ∈ E then 1 else 0)) =
      (e.card.factorial : ℝ) * ∑ a ∈ E, ∏ x ∈ a, q x := by
  classical
  have hi (L : ι → α) : Function.Injective (fun v : e ↦ L v) ↔ Set.InjOn L e :=
    ⟨fun h _ hx _ hy heq ↦ congrArg Subtype.val (h (a₁ := ⟨_, hx⟩) (a₂ := ⟨_, hy⟩) heq),
      fun h x y heq ↦ Subtype.ext (h x.2 y.2 heq)⟩
  have himg (L : ι → α) : univ.image (fun v : e ↦ L v) = e.image L := by
    ext x
    simp [mem_image]
  simp_rw [← hi, ← himg]
  rw [sum_labels_restrict e S q hq (fun f ↦ if Function.Injective f ∧ univ.image f ∈ E then 1 else 0)]
  let V := (Fintype.piFinset (fun _ : e ↦ S)).filter Function.Injective
  simp_rw [mul_ite, mul_one, mul_zero, ← sum_filter, ← filter_filter]
  change (∑ f ∈ V.filter (fun f ↦ univ.image f ∈ E), ∏ v, q (f v)) = _
  rw [← sum_fiberwise_eq_sum_filter V E (fun f ↦ univ.image f)]
  rw [mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  simpa only [V, filter_filter] using sum_label_bijections e a S (hE a ha).2.symm (hE a ha).1 q

private theorem weighted_le_finite {α : Type*} [DecidableEq α] {r j m : ℕ}
    (hr : 2 ≤ r) (hm : j ≤ m) (S : Finset α) (q : α → ℝ)
    (hq_nonneg : ∀ x ∈ S, 0 ≤ q x) (hq_sum : ∑ x ∈ S, q x = 1)
    (E : Finset (Finset α)) (hE_sub : ∀ e ∈ E, e ⊆ S ∧ e.card = j)
    (hE_adm : ∀ T : Finset α, T ⊆ S → T.card = j + 1 → (E.filter (· ⊆ T)).card ≤ r) :
    (j.factorial : ℝ) * (∑ e ∈ E, ∏ x ∈ e, q x) ≤ (turanDensityFinite r j m : ℝ) := by
  classical
  let B := (univ : Finset (Fin m)).powersetCard j
  let U := Fintype.piFinset (fun _ : Fin m ↦ S)
  let W (L : Fin m → α) := ∏ v, q (L v)
  let H (L : Fin m → α) := B.filter (fun e : Finset (Fin m) ↦ Set.InjOn L e ∧ e.image L ∈ E)
  have hW : (∑ L ∈ U, W L) = 1 := by simp [U, W, sum_prod_piFinset, hq_sum]
  have havg : (∑ L ∈ U, W L * (H L).card) =
      (m.choose j : ℝ) * ((j.factorial : ℝ) * ∑ e ∈ E, ∏ x ∈ e, q x) := calc
    _ = ∑ e ∈ B, ∑ L ∈ U, W L * (if Set.InjOn L e ∧ e.image L ∈ E then 1 else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun L _ ↦ ?_
      rw [← mul_sum, ← sum_filter]
      simp [H]
    _ = _ := by
      have heq (e : Finset (Fin m)) (he : e ∈ B) :
          (∑ L ∈ U, W L * (if Set.InjOn L e ∧ e.image L ∈ E then 1 else 0)) =
            (j.factorial : ℝ) * ∑ e ∈ E, ∏ x ∈ e, q x := by
        have hc := (mem_powersetCard.mp he).2
        simpa only [hc] using sum_label_event e S q hq_sum E (fun a ha ↦ by rw [hc]; exact hE_sub a ha)
      rw [sum_congr rfl heq, sum_const, nsmul_eq_mul]
      simp [B]
  have hbound : (∑ L ∈ U, W L * (H L).card) ≤
      ∑ L ∈ U, W L * ((turanDensityFinite r j m : ℝ) * (m.choose j : ℝ)) := by
    refine sum_le_sum fun L hL ↦ ?_
    have hLS := Fintype.mem_piFinset.mp hL
    exact mul_le_mul_of_nonneg_left
      (card_le_turanDensityFinite_mul (labeled_admissible hr S E hE_adm L hLS) hm)
      (show 0 ≤ W L from prod_nonneg fun x _ ↦ hq_nonneg _ (hLS x))
  rw [havg, ← sum_mul, hW, one_mul, mul_comm (turanDensityFinite r j m : ℝ)] at hbound
  exact le_of_mul_le_mul_left hbound (choose_pos_real hm)

theorem weighted_simplex_sum_le_turanLim {α : Type*} [DecidableEq α]
    {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j)
    (S : Finset α) (q : α → ℝ) (hq_nonneg : ∀ x ∈ S, 0 ≤ q x) (hq_sum : ∑ x ∈ S, q x = 1)
    (E : Finset (Finset α)) (hE_sub : ∀ e ∈ E, e ⊆ S ∧ e.card = j)
    (hE_adm : ∀ T : Finset α, T ⊆ S → T.card = j + 1 → (E.filter (· ⊆ T)).card ≤ r) :
    (j.factorial : ℝ) * ∑ e ∈ E, (∏ x ∈ e, q x) ≤ turanLim r j := by
  have _ := hj
  exact le_turanLim fun _ hm ↦ weighted_le_finite hr hm S q hq_nonneg hq_sum E hE_sub hE_adm

/-! ### Uniform labels and relative comparison -/

private theorem uniform_weight_mass {α : Type*} {j : ℕ} (E : Finset (Finset α))
    (hE : ∀ a ∈ E, a.card = j) (n : ℝ) :
    (j.factorial : ℝ) * (∑ e ∈ E, ∏ _x ∈ e, n⁻¹) = (j.factorial : ℝ) * E.card / n ^ j := by
  have h (e : Finset α) (he : e ∈ E) : (∏ _x ∈ e, n⁻¹) = (n ^ j)⁻¹ := by
    rw [prod_const, hE e he, inv_pow]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

private theorem uniform_weight_sum (α : Type*) [Fintype α] (hn : 0 < Fintype.card α) :
    (∑ _x : α, (Fintype.card α : ℝ)⁻¹) = 1 := by
  rw [sum_const, nsmul_eq_mul, card_univ, mul_inv_cancel₀ (by exact_mod_cast hn.ne')]

private theorem one_sub_choose_div_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    1 - (j.choose 2 : ℝ) / n ≤ (n.descFactorial j : ℝ) / (n : ℝ) ^ j := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hprod (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n) :
      1 - (∑ i ∈ s, (i : ℝ) / n) ≤ ∏ i ∈ s, (1 - (i : ℝ) / n) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha]
      have ha' : 0 ≤ 1 - (a : ℝ) / n :=
        sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hs a (mem_insert_self _ _)))
      have h := mul_le_mul_of_nonneg_left (ih fun i hi ↦ hs i (mem_insert_of_mem hi)) ha'
      have hcross := mul_nonneg (show 0 ≤ (a : ℝ) / n by positivity)
        (show 0 ≤ ∑ i ∈ s, (i : ℝ) / n from sum_nonneg fun i _ ↦ by positivity)
      nlinarith
  have h := hprod (range j) fun i hi ↦ (Nat.le_of_lt (mem_range.mp hi)).trans hj
  rw [← sum_div, ← Nat.cast_sum, sum_range_id, ← Nat.choose_two_right] at h
  refine h.trans_eq ?_
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (n : ℝ) ^ j = ∏ _i ∈ range j, (n : ℝ) by simp, ← prod_div_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_sub ((Nat.le_of_lt (mem_range.mp hi)).trans hj), sub_div, div_self hn'.ne']

private theorem sum_fiber_admissible {α : Type*} [DecidableEq α] [AddCommGroup α]
    {j : ℕ} (B : Finset (Finset α)) (hB : ∀ e ∈ B, e.card = j) (c : α)
    {T : Finset α} (hT : T.card = j + 1) :
    ((B.filter (fun e ↦ ∑ x ∈ e, x = c)).filter (· ⊆ T)).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨heB, hec⟩ := mem_filter.mp (mem_filter.mp he).1
  obtain ⟨hfB, hfc⟩ := mem_filter.mp (mem_filter.mp hf).1
  obtain ⟨x, hx, rfl⟩ := exists_erase_eq (mem_filter.mp he).2 (by rw [hB e heB, hT])
  obtain ⟨y, hy, rfl⟩ := exists_erase_eq (mem_filter.mp hf).2 (by rw [hB f hfB, hT])
  have hxsum := T.sum_erase_add id hx
  have hysum := T.sum_erase_add id hy
  change (∑ v ∈ T.erase x, v) + x = ∑ v ∈ T, v at hxsum
  change (∑ v ∈ T.erase y, v) + y = ∑ v ∈ T, v at hysum
  rw [hec] at hxsum
  rw [hfc] at hysum
  rw [add_left_cancel (hxsum.trans hysum.symm)]

private theorem modular_lower_finite {r j m : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) (hm : j ≤ m) :
    (1 : ℝ) / (2 * (j : ℝ) ^ 2) ≤ (turanDensityFinite r j m : ℝ) := by
  classical
  let n := j ^ 2
  have hn : 0 < n := by dsimp [n]; positivity
  have : NeZero n := ⟨hn.ne'⟩
  let A := ZMod n
  have hA : Fintype.card A = n := ZMod.card n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let B := (univ : Finset A).powersetCard j
  let E (c : A) := B.filter (fun e ↦ ∑ x ∈ e, x = c)
  have hE (c : A) : ∀ e ∈ E c, e.card = j := fun e he ↦
    (mem_powersetCard.mp (mem_filter.mp he).1).2
  -- Average over target sums after taking the expectation over labelings.
  have hbound (c : A) : ((j.factorial : ℝ) * (E c).card / (n : ℝ) ^ j) ≤
      (turanDensityFinite r j m : ℝ) := by
    rw [← uniform_weight_mass (E c) (hE c)]
    refine weighted_le_finite hr hm univ (fun _ : A ↦ (n : ℝ)⁻¹)
      (fun _ _ ↦ by positivity) ?_ (E c) (fun e he ↦ ⟨subset_univ _, hE c e he⟩) ?_
    · simpa only [hA] using uniform_weight_sum A (by rwa [hA])
    · exact fun T _ hT ↦ (sum_fiber_admissible B (fun e he ↦ (mem_powersetCard.mp he).2) c hT).trans
        (by omega)
  have hcount : (∑ c : A, (E c).card) = n.choose j := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ ↦ mem_univ _)]
    simp [B, hA]
  have hs := sum_le_sum (s := (univ : Finset A)) fun c _ ↦ hbound c
  rw [← sum_div, ← mul_sum, ← Nat.cast_sum, hcount, sum_const, nsmul_eq_mul, card_univ, hA,
    ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose] at hs
  have hchoose : (j.choose 2 : ℝ) / n ≤ 1 / 2 := by
    apply (div_le_iff₀ hn').mpr
    rw [Nat.cast_choose_two]
    have hcast : (n : ℝ) = (j : ℝ) ^ 2 := by simp [n]
    rw [hcast]
    nlinarith [show 0 ≤ (j : ℝ) by positivity]
  have hjn : j ≤ n := le_self_pow₀ hj (by decide)
  have hp := one_sub_choose_div_le hn hjn
  apply (div_le_iff₀ (show 0 < 2 * (j : ℝ) ^ 2 by positivity)).mpr
  have hcast : (n : ℝ) = (j : ℝ) ^ 2 := by simp [n]
  rw [← hcast]
  linarith

theorem one_div_two_mul_sq_le_turanLim {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (1 : ℝ) / (2 * (j : ℝ) ^ 2) ≤ turanLim r j :=
  le_turanLim fun _ hm ↦ modular_lower_finite hr hj hm

private theorem le_cube {j : ℕ} (hj : 2 ≤ j) : j ≤ j ^ 3 :=
  le_self_pow₀ (by omega) (by decide)

theorem cCoeff_mul_le_turanLim {r j : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) :
    (cCoeff r j : ℝ) * (1 - (Nat.choose j 2 : ℝ) / ((j : ℝ) ^ 3)) ≤ turanLim r j := by
  let n := j ^ 3
  have hjn : j ≤ n := le_cube hj
  have hn : 0 < n := by omega
  obtain ⟨H, hH, hc⟩ := exists_simplexAdmissible_attainer r j n
  have hw := weighted_simplex_sum_le_turanLim hr (by omega : 1 ≤ j) univ
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun _ _ ↦ by positivity)
    (by simpa using uniform_weight_sum (Fin n) (by simpa using hn)) H
    (fun e he ↦ ⟨subset_univ _, hH.1 e he⟩) (fun T _ ↦ hH.2 T)
  rw [uniform_weight_mass H hH.1, hc, ← mul_assoc, mul_right_comm, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, mul_comm (↑(n.descFactorial j) : ℝ), mul_div_assoc] at hw
  have h := mul_le_mul_of_nonneg_left (one_sub_choose_div_le hn hjn) (turanDensityFinite_nonneg r j n)
  simpa [cCoeff, show ¬ j ≤ 1 by omega, n] using h.trans hw

theorem turanLim_le_cCoeff {r : ℕ} (hr : 2 ≤ r) (j : ℕ) : turanLim r j ≤ (cCoeff r j : ℝ) := by
  have _ := hr
  unfold cCoeff
  split
  · simpa using turanLim_le_one r j
  · exact turanLim_le_finite r j (j ^ 3) (le_cube (by omega))

/-! ### Inclusion–exclusion polynomial -/

open Polynomial

private def jSets (j m : ℕ) : Finset (Finset (Fin m)) := univ.powersetCard j

private def forbiddenFamilies (r j m : ℕ) : Finset (Finset (Finset (Fin m))) :=
  ((jSets j m).powersetCard (r + 1)).filter
    (fun F ↦ ∃ T ∈ jSets (j + 1) m, ∀ e ∈ F, e ⊆ T)

/-- Henriksson's inclusion–exclusion polynomial, with the exponent given by the union of
the chosen forbidden families. -/
noncomputable def polyI (r j : ℕ) : Polynomial ℤ :=
  ∑ D ∈ (forbiddenFamilies r j (j ^ 3)).powerset,
    let u := (D.biUnion id).card
    (-1) ^ D.card * X ^ u * (1 + X) ^ ((jSets j (j ^ 3)).card - u)

private theorem mem_jSets {j m : ℕ} {e : Finset (Fin m)} : e ∈ jSets j m ↔ e.card = j := by
  simp [jSets, mem_powersetCard]

private theorem mem_forbiddenFamilies {r j m : ℕ} {F : Finset (Finset (Fin m))} :
    F ∈ forbiddenFamilies r j m ↔ F ⊆ jSets j m ∧ F.card = r + 1 ∧
      ∃ T ∈ jSets (j + 1) m, ∀ e ∈ F, e ⊆ T := by
  simp only [forbiddenFamilies, mem_filter, mem_powersetCard, and_assoc]

private theorem admissible_iff_avoids {r j m : ℕ} {H : Finset (Finset (Fin m))} :
    IsSimplexAdmissible r j m H ↔
      H ⊆ jSets j m ∧ ∀ F ∈ forbiddenFamilies r j m, ¬ F ⊆ H := by
  constructor
  · intro h
    refine ⟨fun e he ↦ mem_jSets.mpr (h.1 e he), ?_⟩
    intro F hF hFH
    obtain ⟨_, hFc, T, hT, hFT⟩ := mem_forbiddenFamilies.mp hF
    have hle := card_le_card (show F ⊆ H.filter (· ⊆ T) from
      fun e he ↦ mem_filter.mpr ⟨hFH he, hFT e he⟩)
    rw [hFc] at hle
    exact (Nat.not_succ_le_self r) (hle.trans (h.2 T (mem_jSets.mp hT)))
  · rintro ⟨hH, havoid⟩
    refine ⟨fun e he ↦ mem_jSets.mp (hH he), fun T hT ↦ ?_⟩
    by_contra! h
    obtain ⟨F, hF, hFc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    have hFH := hF.trans (filter_subset _ _)
    exact havoid F (mem_forbiddenFamilies.mpr ⟨hFH.trans hH, hFc,
      T, mem_jSets.mpr hT, fun e he ↦ (mem_filter.mp (hF he)).2⟩) hFH

private theorem sum_superset_X_pow {β : Type*} [DecidableEq β] {B U : Finset β} (hUB : U ⊆ B) :
    (∑ H ∈ B.powerset.filter (U ⊆ ·), (X : Polynomial ℤ) ^ H.card) =
      X ^ U.card * (1 + X) ^ (B.card - U.card) := by
  have h (R : Finset β) (hR : R ∈ (B \ U).powerset) : Disjoint U R :=
    disjoint_of_subset_right (mem_powerset.mp hR) disjoint_sdiff
  calc
    _ = ∑ R ∈ (B \ U).powerset, (X : Polynomial ℤ) ^ (U.card + R.card) := by
      symm
      refine sum_bij' (fun R _ ↦ U ∪ R) (fun H _ ↦ H \ U) ?_ ?_ ?_ ?_ ?_
      · intro R hR
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hUB
          ((mem_powerset.mp hR).trans sdiff_subset)), subset_union_left⟩
      · intro H hH
        exact mem_powerset.mpr (sdiff_subset_sdiff_left U (mem_powerset.mp (mem_filter.mp hH).1))
      · intro R hR
        exact union_sdiff_cancel_left (h R hR)
      · intro H hH
        exact union_sdiff_of_subset (mem_filter.mp hH).2
      · intro R hR
        rw [card_union_of_disjoint (h R hR)]
    _ = _ := by
      simp_rw [pow_add]
      rw [← mul_sum, ← card_sdiff_of_subset hUB]
      simpa [add_comm] using congrArg (X ^ U.card * ·)
        (sum_pow_mul_eq_add_pow (X : Polynomial ℤ) 1 (B \ U))

private theorem polyI_eq_enumerator (r j : ℕ) :
    polyI r j =
      ∑ H ∈ admissibleFamilies r j (j ^ 3), (X : Polynomial ℤ) ^ H.card := by
  classical
  let m := j ^ 3
  let B := jSets j m
  let F := forbiddenFamilies r j m
  have hsub (D : Finset (Finset (Finset (Fin m)))) (hD : D ∈ F.powerset) :
      D.biUnion id ⊆ B := by
    intro e he
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
    exact (mem_forbiddenFamilies.mp (mem_powerset.mp hD hQ)).1 heQ
  have hfilter (H : Finset (Finset (Fin m))) :
      F.powerset.filter (fun D ↦ D.biUnion id ⊆ H) = (F.filter (· ⊆ H)).powerset := by
    ext D
    rw [mem_filter, mem_powerset, mem_powerset, biUnion_subset]
    exact ⟨fun ⟨hDF, hDH⟩ Q hQ ↦ mem_filter.mpr ⟨hDF hQ, hDH Q hQ⟩,
      fun h ↦ ⟨fun _ hQ ↦ (mem_filter.mp (h hQ)).1, fun _ hQ ↦ (mem_filter.mp (h hQ)).2⟩⟩
  have henum : B.powerset.filter (fun H ↦ ∀ Q ∈ F, ¬ Q ⊆ H) = admissibleFamilies r j m := by
    ext H
    simp only [mem_filter, mem_powerset, mem_admissibleFamilies]
    exact admissible_iff_avoids.symm
  calc
    polyI r j = ∑ D ∈ F.powerset, (-1 : Polynomial ℤ) ^ D.card *
        (∑ H ∈ B.powerset.filter (D.biUnion id ⊆ ·), X ^ H.card) := by
      unfold polyI
      refine sum_congr rfl fun D hD ↦ ?_
      rw [sum_superset_X_pow (hsub D hD), mul_assoc]
    _ = ∑ H ∈ B.powerset, (∑ D ∈ (F.filter (· ⊆ H)).powerset, (-1 : Polynomial ℤ) ^ D.card)
        * X ^ H.card := by
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun H _ ↦ ?_
      rw [← sum_filter, hfilter, sum_mul]
    _ = ∑ H ∈ admissibleFamilies r j m, X ^ H.card := by
      rw [← henum, sum_filter]
      refine sum_congr rfl fun H _ ↦ ?_
      have h := sum_pow_mul_eq_add_pow (-1 : Polynomial ℤ) 1 (F.filter (· ⊆ H))
      simp only [one_pow, mul_one, neg_add_cancel] at h
      rw [h]
      by_cases ha : ∀ Q ∈ F, ¬ Q ⊆ H
      · have he : F.filter (· ⊆ H) = ∅ := by simpa [filter_eq_empty_iff] using ha
        simp only [if_pos ha, he, card_empty, pow_zero, one_mul]
      · have hp : (F.filter (· ⊆ H)).card ≠ 0 := by
          simpa [card_eq_zero, filter_eq_empty_iff] using ha
        simp only [if_neg ha, zero_pow hp, zero_mul]

private theorem natDegree_enumerator {β : Type*} {A : Finset β}
    (hA : A.Nonempty) (f : β → ℕ) :
    (∑ H ∈ A, (X : Polynomial ℤ) ^ f H).natDegree = A.sup f := by
  obtain ⟨H, hH, hc⟩ := A.exists_mem_eq_sup hA f
  apply le_antisymm
  · refine natDegree_sum_le_of_forall_le _ _ fun G hG ↦ ?_
    simpa using (le_sup (f := f) hG)
  · apply le_natDegree_of_ne_zero
    rw [finsetSum_coeff]
    apply ne_of_gt
    calc
      0 < ((X : Polynomial ℤ) ^ f H).coeff (A.sup f) := by simp [hc]
      _ ≤ ∑ G ∈ A, ((X : Polynomial ℤ) ^ f G).coeff (A.sup f) :=
        single_le_sum (f := fun G ↦ ((X : Polynomial ℤ) ^ f G).coeff (A.sup f))
          (fun G _ ↦ by simp only [coeff_X_pow]; split <;> norm_num) hH

theorem cCoeff_eq_normalized_deg_polyI {r j : ℕ} (hj : 2 ≤ j) :
    (cCoeff r j : ℝ) = ((polyI r j).natDegree : ℝ) / (Nat.choose (j ^ 3) j : ℝ) := by
  have he : IsSimplexAdmissible r j (j ^ 3) ∅ := by simp [IsSimplexAdmissible]
  rw [cCoeff, if_neg (by omega), finite_eq_div, polyI_eq_enumerator,
    natDegree_enumerator ⟨∅, mem_admissibleFamilies.mpr he⟩]

end Erdos538
