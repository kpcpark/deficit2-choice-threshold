import MassCount

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

theorem restricted_choiceSets (B C : ι → Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (sub : ∀ i, C i ⊆ B i) (T : Finset α) :
    T ∈ choiceSets C ↔ T ∈ choiceSets B ∧ ∀ x ∈ T, ∃ i, x ∈ C i := by
  have cd : Pairwise fun i j => Disjoint (C i) (C j) :=
    fun i j h => (bd h).mono (sub i) (sub j)
  rw [mem_choiceSets_iff C cd,mem_choiceSets_iff B bd]
  constructor
  · rintro ⟨rep,inside⟩
    refine ⟨⟨?_,fun x hx => ?_⟩,inside⟩
    · intro i
      obtain ⟨x,hx,hp⟩ := rep i
      refine ⟨x,hx,sub i hp.1,fun y hy hyi => ?_⟩
      obtain ⟨j,hj⟩ := inside y hy
      have h : j=i := by
        by_contra hn
        exact disjoint_left.mp (bd hn) (sub j hj) hyi
      subst j
      exact hp.2 y hy hj
    · obtain ⟨i,hi⟩ := inside x hx
      exact ⟨i,sub i hi⟩
  · rintro ⟨⟨rep,_⟩,inside⟩
    refine ⟨?_,inside⟩
    intro i
    obtain ⟨x,hx,hp⟩ := rep i
    obtain ⟨j,hj⟩ := inside x hx
    have h : j=i := by
      by_contra hn
      exact disjoint_left.mp (bd hn) (sub j hj) hp.1
    subst j
    exact ⟨x,hx,hj,fun y hy hyi => hp.2 y hy (sub i hyi)⟩

def markBlock [DecidableEq ι] (B : ι → Finset α) (i : ι) (M : Finset α) (j : ι) :
    Finset α := if j = i then B j ∩ M else B j

omit [Fintype ι] in
theorem markBlock_sub [DecidableEq ι] (B : ι → Finset α) (i : ι) (M : Finset α) :
    ∀ j, markBlock B i M j ⊆ B j := by
  intro j
  unfold markBlock
  split
  · exact inter_subset_left
  · exact Subset.rfl

theorem choiceSets_markBlock [DecidableEq ι] (B : ι → Finset α) (i : ι) (M : Finset α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) :
    choiceSets (markBlock B i M) = (by
      classical exact (choiceSets B).filter (fun T => Meet T (B i ∩ M))) := by
  classical
  ext T
  rw [restricted_choiceSets B _ bd (markBlock_sub B i M),mem_filter]
  constructor
  · rintro ⟨hb,inside⟩
    refine ⟨hb,?_⟩
    obtain ⟨rep,_⟩ := (mem_choiceSets_iff B bd T).mp hb
    obtain ⟨x,hx,hp⟩ := rep i
    obtain ⟨j,hj⟩ := inside x hx
    have hj' : j=i := by
      by_contra hn
      exact disjoint_left.mp (bd hn) (markBlock_sub B i M j hj) hp.1
    subst j
    exact ⟨x,hx,by simpa [markBlock] using hj⟩
  · rintro ⟨hb,z,hzt,hzm⟩
    refine ⟨hb,?_⟩
    intro x hxt
    obtain ⟨rep,inside⟩ := (mem_choiceSets_iff B bd T).mp hb
    obtain ⟨j,hj⟩ := inside x hxt
    refine ⟨j,?_⟩
    by_cases h : j=i
    · subst j
      obtain ⟨v,_,hp⟩ := rep i
      have hEq := (hp.2 x hxt hj).trans (hp.2 z hzt (mem_inter.mp hzm).1).symm
      simpa [markBlock,hEq] using hzm
    · simp [markBlock,h,hj]

theorem count_markBlock [DecidableEq ι] (B : ι → Finset α) (i : ι) (M : Finset α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) :
    (choiceSets (markBlock B i M)).card =
      ∏ j, (if j=i then (B j ∩ M).card else (B j).card) := by
  rw [card_choiceSets _ (fun j k h => (bd h).mono (markBlock_sub B i M j) (markBlock_sub B i M k))]
  exact prod_congr rfl fun j _ => by by_cases h : j=i <;> simp [markBlock,h]

/-- The selected color in block i belongs to M, and at least one
    selected color meets Q. This is the slice used by the pendent family. -/
theorem count_marked_meeting [DecidableEq ι] (B : ι → Finset α) (i : ι) (M Q : Finset α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) :
    (by classical exact ((choiceSets (markBlock B i M)).filter (fun T => Meet T Q)).card) +
      (∏ j, ((markBlock B i M j) \ Q).card) =
      (∏ j, (markBlock B i M j).card) := by
  classical
  let C := markBlock B i M
  have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => (bd h).mono (markBlock_sub B i M j) (markBlock_sub B i M k)
  change ((choiceSets C).filter (fun T => Meet T Q)).card + _ = _
  have he : ((choiceSets C).filter (fun T => Meet T Q)) =
      ((choiceSets C).filter (fun T => ¬ Disjoint T Q)) := by
    ext T
    simp [meet_iff_not_disjoint]
  rw [he,← card_choiceSets C cd]
  have hpart := card_filter_add_card_filter_not (s := choiceSets C) (fun T => Disjoint T Q)
  rw [← choiceSets_avoid C cd] at hpart
  rw [card_choiceSets _ (fun j k h => (cd h).mono sdiff_subset sdiff_subset)] at hpart
  simpa [C,add_comm] using hpart

/-- The nonzero special slice of the pendent pattern: choose d₀
    in the distinguished block, neutral colors elsewhere, and insert a. -/
noncomputable def pendentSpecial [DecidableEq ι] (B : ι → Finset α)
    (A D : Finset α) (i : ι) (a d0 : α) : Finset (Finset α) :=
  (choiceSets (fun j => if j=i then {d0} else neutralBlocks B A D j)).image
    (fun T => insert a T)

theorem pendentSpecial_card [DecidableEq ι] (B : ι → Finset α)
    (A D : Finset α) (i : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k))
    (hdo : d0 ∈ B i) (hao : Outside B a) :
    (pendentSpecial B A D i a d0).card =
      ∏ j ∈ (Finset.univ : Finset ι).erase i, (neutralBlocks B A D j).card := by
  classical
  let C (j : ι) := if j=i then ({d0}:Finset α) else neutralBlocks B A D j
  have sub (j : ι) : C j ⊆ B j := by
    by_cases h : j=i
    · subst j
      simpa [C] using hdo
    · rw [show C j = neutralBlocks B A D j by simp [C,h]]
      exact sdiff_subset
  have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => (bd h).mono (sub j) (sub k)
  have ha (T : Finset α) (ht : T ∈ choiceSets C) : a ∉ T := by
    intro hm
    obtain ⟨j,hj⟩ := ((mem_choiceSets_iff C cd T).mp ht).2 a hm
    exact hao j (sub j hj)
  have inj : Set.InjOn (fun T : Finset α => insert a T) (choiceSets C : Set (Finset α)) := by
    intro R hr T ht e
    have ee := congrArg (fun U : Finset α => U.erase a) e
    change (insert a R).erase a = (insert a T).erase a at ee
    simpa only [erase_insert (ha R hr),erase_insert (ha T ht)] using ee
  change ((choiceSets C).image (fun T => insert a T)).card = _
  rw [card_image_of_injOn inj,card_choiceSets C cd]
  rw [← mul_prod_erase Finset.univ (fun j => (C j).card) (mem_univ i)]
  simp only [C,if_pos,card_singleton,one_mul]
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem mem_pendentSpecial_iff [DecidableEq ι] (B : ι → Finset α)
    (A D T : Finset α) (i : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A) :
    T ∈ pendentSpecial B A D i a d0 ↔
      T ∈ oneATargets B A D ∧ a ∈ T ∧ d0 ∈ T ∧ Private T D d0 := by
  classical
  let C (j : ι) := if j=i then ({d0}:Finset α) else neutralBlocks B A D j
  let V (j : ι) := B j \ A
  have sub (j : ι) : C j ⊆ V j := by
    intro z hz
    by_cases h : j=i
    · subst j
      have hzd : z=d0 := by simpa [C] using hz
      subst z
      exact mem_sdiff.mpr ⟨hdi,fun h => disjoint_left.mp hAD h hdD⟩
    · have hzn : z ∈ neutralBlocks B A D j := by simpa only [C,if_neg h] using hz
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hzn).1,
        fun h => (mem_sdiff.mp hzn).2 (mem_union_left _ h)⟩
  have vd : Pairwise fun j k => Disjoint (V j) (V k) :=
    fun j k h => (bd h).mono sdiff_subset sdiff_subset
  have had : a ≠ d0 := fun h => hao i (h.symm ▸ hdi)
  change T ∈ (choiceSets C).image (fun T => insert a T) ↔ _
  constructor
  · intro hm
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hm
    obtain ⟨hv,inside⟩ := (restricted_choiceSets V C vd sub R).mp hR
    obtain ⟨rep,_⟩ := (mem_choiceSets_iff V vd R).mp hv
    have hdr : d0 ∈ R := by
      obtain ⟨x,hx,hp⟩ := rep i
      obtain ⟨j,hj⟩ := inside x hx
      have hj' : j=i := by
        by_contra hn
        exact disjoint_left.mp (vd hn) (sub j hj) hp.1
      subst j
      have hxd : x=d0 := by simpa [C] using hj
      exact hxd ▸ hx
    refine ⟨mem_image.mpr ⟨(a,R),mem_product.mpr ⟨(mem_exteriorPalette B A a).mpr ⟨haA,hao⟩,
      mem_filter.mpr ⟨hv,⟨d0,hdr,hdD⟩⟩⟩,rfl⟩,
      mem_insert_self _ _,mem_insert_of_mem hdr,hdD,?_⟩
    intro z hz hzD
    rcases mem_insert.mp hz with rfl | hz
    · exact False.elim (disjoint_left.mp hAD haA hzD)
    obtain ⟨j,hj⟩ := inside z hz
    by_cases h : j=i
    · subst j
      simpa [C] using hj
    · have hzn : z ∈ neutralBlocks B A D j := by simpa only [C,if_neg h] using hj
      exact False.elim ((mem_sdiff.mp hzn).2 (mem_union_right _ hzD))
  · rintro ⟨hT,ha,hd,hpd⟩
    obtain ⟨⟨b,R⟩,hp,rfl⟩ := mem_image.mp hT
    obtain ⟨hbo,hR⟩ := mem_product.mp hp
    obtain ⟨hV,_⟩ := mem_filter.mp hR
    obtain ⟨rep,inside⟩ := (mem_choiceSets_iff V vd R).mp hV
    have hab : a=b := (mem_insert.mp ha).resolve_right (fun h => by
      obtain ⟨j,hj⟩ := inside a h
      exact hao j (mem_sdiff.mp hj).1)
    subst b
    have hdr : d0 ∈ R := (mem_insert.mp hd).resolve_left had.symm
    have hdV : d0 ∈ V i := mem_sdiff.mpr ⟨hdi,fun h => disjoint_left.mp hAD h hdD⟩
    have hc : R ∈ choiceSets C := by
      refine (restricted_choiceSets V C vd sub R).mpr ⟨hV,?_⟩
      intro z hz
      obtain ⟨j,hj⟩ := inside z hz
      refine ⟨j,?_⟩
      by_cases h : j=i
      · subst j
        obtain ⟨v,_,hp⟩ := rep i
        have hzd := (hp.2 z hz hj).trans (hp.2 d0 hdr hdV).symm
        simp [C,hzd]
      · have hzD : z ∉ D := fun hh => by
          have hzd := hpd.2 z (mem_insert_of_mem hz) hh
          exact (bd h |> disjoint_left.mp) (mem_sdiff.mp hj).1 (hzd.symm ▸ hdi)
        simp only [C,if_neg h]
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
          by simp [(mem_sdiff.mp hj).2,hzD]⟩
    exact mem_image.mpr ⟨R,hc,rfl⟩

#print axioms restricted_choiceSets
#print axioms choiceSets_markBlock
#print axioms count_markBlock
#print axioms count_marked_meeting
#print axioms pendentSpecial_card
#print axioms mem_pendentSpecial_iff
end XILONAI.Transversals
