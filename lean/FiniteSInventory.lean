import FiniteSCard
namespace XILONAI.FiniteS
open Finset BipartiteChoice XILONAI.FiniteT
set_option autoImplicit false

def coversList (P : Finset (Finset (Fin 5))) : Prop :=
  3≤P.card ∧ Covers P univ ∧ ∀ Q∈P,¬ Covers (P.erase Q) univ

instance (P : Finset (Finset (Fin 5))) : Decidable (coversList P) :=
  inferInstanceAs (Decidable (3≤P.card ∧ Covers P univ ∧ ∀ Q∈P,¬ Covers (P.erase Q) univ))

theorem allowed_exact : (allowed.map decode5).toFinset = suppS 5 := by decide +kernel
theorem allowed_nodup : (allowed.map decode5).Nodup := by decide +kernel

theorem pick_subset (d : ℕ) (l t : List ℕ) (ht : t∈pickUpTo d l) : t.Sublist l := by
  induction l generalizing d t with
  | nil => cases d <;> simp_all [pickUpTo]
  | cons k ks ih =>
    cases d with
    | zero =>
      simp only [pickUpTo,List.mem_singleton] at ht
      subst t
      exact List.nil_sublist _
    | succ d =>
      simp only [pickUpTo,List.mem_append,List.mem_map] at ht
      rcases ht with ht|⟨u,hu,rfl⟩
      · exact (ih _ _ ht).cons _
      · exact (ih _ _ hu).cons_cons _

private theorem joined_bit_acc (t : List ℕ) (c i : ℕ) :
    (t.foldl (· ||| ·) c).testBit i = true ↔ c.testBit i = true ∨ ∃ k ∈ t, k.testBit i = true := by
  induction t generalizing c with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.mem_cons]
    aesop

private theorem joined_bound_acc (t : List ℕ) (c : ℕ) (hc : c < 2^5)
    (ht : ∀ k ∈ t, k < 2^5) : t.foldl (· ||| ·) c < 2^5 := by
  induction t generalizing c with
  | nil => exact hc
  | cons k t ih =>
    exact ih _ (Nat.or_lt_two_pow hc (ht k (by simp))) (fun j hj => ht j (by simp [hj]))

private theorem full_bits : ∀ i : Fin 5, (31:ℕ).testBit i.val = true := by decide +kernel

private theorem joined_cover (t : List ℕ) (ht : t.Sublist allowed) :
    joined t = 31 ↔ Covers (coverOf decode5 t) univ := by
  have H (i : Fin 5) : (joined t).testBit i.val = true ↔ i ∈ (coverOf decode5 t).biUnion id := by
    simp only [joined, joined_bit_acc, Nat.zero_testBit, Bool.false_eq_true, false_or,
      coverOf, mem_biUnion, id_eq, List.mem_toFinset, List.mem_map, decode5]
    aesop
  constructor
  · intro j i _
    exact (H i).mp (j ▸ full_bits i)
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 5
    · have hp := (H ⟨i,hi⟩).mpr (h (mem_univ _))
      exact hp.trans (full_bits ⟨i,hi⟩).symm
    · have hl : joined t < 2^5 := joined_bound_acc t 0 (by decide)
        (fun k hk => List.mem_range.mp (List.mem_filter.mp (ht.subset hk)).1)
      have hd : 2^5 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.testBit_lt_two_pow (hl.trans_le hd)).trans
        (Nat.testBit_lt_two_pow ((by decide : 31 < 2^5).trans_le hd)).symm

private theorem cover_erase_allowed (t : List ℕ) (ht : t.Sublist allowed) (k : ℕ) (hk : k ∈ t) :
    coverOf decode5 (t.erase k) = (coverOf decode5 t).erase (decode5 k) := by
  have hn := ht.nodup (List.Nodup.of_map decode5 allowed_nodup)
  ext Q
  simp only [coverOf, List.mem_toFinset, List.mem_map, mem_erase]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have hj0 := List.mem_of_mem_erase hj
    refine ⟨?_,j,hj0,rfl⟩
    intro e
    have e' := List.inj_on_of_nodup_map allowed_nodup (ht.subset hj0) (ht.subset hk) e
    exact hn.not_mem_erase (e' ▸ hj)
  · rintro ⟨hne,j,hj,rfl⟩
    have hne' : j ≠ k := fun e => hne (congrArg decode5 e)
    exact ⟨j, (List.mem_erase_of_ne hne').2 hj, rfl⟩

theorem term_table : ∀ t∈pickUpTo 5 allowed, isTerm t = true ↔ coversList (coverOf decode5 t) := by
  intro t hp
  have hs := pick_subset _ _ _ hp
  have hN := (hs.map decode5).nodup allowed_nodup
  have hc : (coverOf decode5 t).card = t.length := by
    rw [coverOf,List.toFinset_card_of_nodup hN,List.length_map]
  simp only [isTerm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne, coversList, hc, ← joined_cover t hs]
  constructor
  · rintro ⟨⟨h3, hcov⟩, hmin⟩
    refine ⟨h3,hcov,?_⟩
    intro Q hQ
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hQ)
    rw [← cover_erase_allowed t hs k hk, ← joined_cover _ (List.erase_sublist.trans hs)]
    exact hmin k hk
  · rintro ⟨h3,hcov,hmin⟩
    refine ⟨⟨h3,hcov⟩,?_⟩
    intro k hk
    have hQ : decode5 k ∈ coverOf decode5 t :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,hk,rfl⟩)
    have h := hmin _ hQ
    rwa [← cover_erase_allowed t hs k hk, ← joined_cover _ (List.erase_sublist.trans hs)] at h

theorem inventory_S_exact :
    (terms.map (coverOf decode5)).toFinset =
      (minimalCovers (suppS 5) univ).filter (fun P => 3≤P.card) := by
  ext P
  simp only [List.mem_toFinset,List.mem_map,terms,List.mem_filter,
    ←fastCovers_eq,fastCovers,mem_filter,mem_powerset]
  constructor
  · rintro ⟨t,⟨hPick,hTerm⟩,rfl⟩
    have H := (term_table t hPick).mp hTerm
    have hsub : coverOf decode5 t⊆suppS 5 := by
      rw [←allowed_exact]
      intro Q hQ
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hQ)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,(pick_subset _ _ _ hPick).subset hm,rfl⟩)
    exact ⟨⟨hsub,H.2⟩,H.1⟩
  · rintro ⟨⟨hsub,hcov,hmin⟩,h3⟩
    let pred := fun m => decide (decode5 m∈P)
    let t := allowed.filter pred
    have E : coverOf decode5 t = P := by
      ext Q
      simp only [coverOf,List.mem_toFinset,List.mem_map,t,List.mem_filter,pred,decide_eq_true_eq]
      constructor
      · rintro ⟨m,⟨_,hm⟩,rfl⟩
        exact hm
      · intro hQ
        have h := hsub hQ
        rw [←allowed_exact] at h
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact ⟨m,⟨hm,hQ⟩,rfl⟩
    have hN : (t.map decode5).Nodup := ((List.filter_sublist (p:=pred)).map _).nodup allowed_nodup
    have hcard : P.card=t.length := by
      rw [←E,coverOf,List.toFinset_card_of_nodup hN,List.length_map]
    have hP : P∈minimalCovers (suppS 5) univ := by
      rw [←fastCovers_eq,fastCovers,mem_filter,mem_powerset]
      exact ⟨hsub,hcov,hmin⟩
    have h5 : P.card≤5 := by simpa using minimal_cover_card_le _ _ _ hP
    have hPick := filter_mem_pickUpTo 5 allowed pred (hcard ▸ h5)
    refine ⟨t,⟨hPick,(term_table t hPick).mpr ?_⟩,E⟩
    rw [E]
    exact ⟨h3,hcov,hmin⟩

private theorem pick_nodup (d : ℕ) (l : List ℕ) (hn : l.Nodup) :
    (pickUpTo d l).Nodup := by
  induction l generalizing d with
  | nil => cases d <;> simp [pickUpTo]
  | cons a l ih =>
    cases d with
    | zero => simp [pickUpTo]
    | succ d =>
      rw [pickUpTo]
      have h := List.nodup_cons.mp hn
      apply (ih (d+1) h.2).append ((ih d h.2).map (fun _ _ e => List.cons.inj e |>.2))
      intro u hu hv
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
      exact h.1 ((pick_subset _ _ _ hu).subset (by simp))

private theorem sublist_unique_of_membership (l u v : List ℕ) (hn : l.Nodup)
    (hu : u.Sublist l) (hv : v.Sublist l)
    (hm : ∀ k, k ∈ u ↔ k ∈ v) : u = v := by
  induction l generalizing u v with
  | nil => rw [List.eq_nil_of_sublist_nil hu, List.eq_nil_of_sublist_nil hv]
  | cons a l ih =>
    have h := List.nodup_cons.mp hn
    rcases List.sublist_cons_iff.mp hu with ul | ⟨ut, eu, ult⟩
    · rcases List.sublist_cons_iff.mp hv with vl | ⟨vt, ev, vlt⟩
      · exact ih u v h.2 ul vl hm
      · rw [ev] at hm
        exact (h.1 (ul.subset ((hm a).2 (by simp)))).elim
    · rcases List.sublist_cons_iff.mp hv with vl | ⟨vt, ev, vlt⟩
      · rw [eu] at hm
        exact (h.1 (vl.subset ((hm a).1 (by simp)))).elim
      · rw [eu, ev] at hm ⊢
        congr 1
        apply ih ut vt h.2 ult vlt
        intro k
        by_cases e : k = a
        · subst k
          exact iff_of_false (fun hu' => h.1 (ult.subset hu')) (fun hv' => h.1 (vlt.subset hv'))
        · simpa only [List.mem_cons, e, false_or] using hm k

theorem inventory_nodup :
    (terms.map (coverOf decode5)).Nodup ∧ ∀ t∈terms,(t.map decode5).Nodup := by
  have ha := List.Nodup.of_map decode5 allowed_nodup
  have hsub (t : List ℕ) (ht : t ∈ terms) : t.Sublist allowed :=
    pick_subset _ _ _ (List.mem_filter.mp ht).1
  constructor
  · have hn : terms.Nodup := (pick_nodup 5 allowed ha).filter _
    apply hn.map_on
    intro u hu v hv e
    apply sublist_unique_of_membership allowed u v ha (hsub u hu) (hsub v hv)
    intro k
    constructor
    · intro hk
      have h1 : decode5 k ∈ coverOf decode5 u :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,hk,rfl⟩)
      rw [e] at h1
      obtain ⟨j,hj,hjk⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      have ej := List.inj_on_of_nodup_map allowed_nodup
        ((hsub v hv).subset hj) ((hsub u hu).subset hk) hjk
      exact ej ▸ hj
    · intro hk
      have h1 : decode5 k ∈ coverOf decode5 v :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,hk,rfl⟩)
      rw [←e] at h1
      obtain ⟨j,hj,hjk⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      have ej := List.inj_on_of_nodup_map allowed_nodup
        ((hsub u hu).subset hj) ((hsub v hv).subset hk) hjk
      exact ej ▸ hj
  · intro t ht
    exact ((hsub t ht).map decode5).nodup allowed_nodup

#print axioms inventory_S_exact
#print axioms inventory_nodup
end XILONAI.FiniteS
