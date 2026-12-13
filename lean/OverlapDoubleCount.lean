import PairCount

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

noncomputable def overlapDoubledAt (B : ι → Finset α) (A D : Finset α) (i : ι) :
    Finset (Finset α) := by
  classical
  exact pairImages (B i ∩ (A \ D)) (B i ∩ (D \ A))
    (choiceSets (fun j : {j // j ≠ i} => neutralBlocks B A D j.1))

theorem overlapDoubledAt_card (B : ι → Finset α) (A D : Finset α) (i : ι)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))  :
    (overlapDoubledAt B A D i).card = ((B i) ∩ (A \ D)).card * ((B i) ∩ (D \ A)).card *
      (by classical exact ∏ j : {j // j ≠ i}, (neutralBlocks B A D j.1).card) := by
  classical
  let C (j : {j // j ≠ i}) := B j.1
  have hC : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => hB (fun e => h (Subtype.ext e))
  unfold overlapDoubledAt
  rw [pairImages_card _ _ _ (sdiff_disjoint.mono inter_subset_right
    (Finset.inter_subset_right.trans sdiff_subset))]
  · congr 1
    exact card_choiceSets (neutralBlocks C A D) (neutral_disj C A D hC)
  · intro R hR
    obtain ⟨ha,hd⟩ := neutral_base_avoids C A D R hC hR
    exact ⟨ha.mono_right (inter_subset_right.trans sdiff_subset),
      hd.mono_right (inter_subset_right.trans sdiff_subset)⟩

theorem mem_overlapDoubledAt_iff (B : ι → Finset α) (A D T : Finset α) (i : ι)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))  :
    T ∈ overlapDoubledAt B A D i ↔ MinHit (Lists B A D) T ∧ DoubledIn B A D i T := by
  classical
  let C (j : {j // j ≠ i}) := B j.1
  have hC : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => hB (fun e => h (Subtype.ext e))
  change T ∈ pairImages (B i ∩ (A \ D)) (B i ∩ (D \ A)) (choiceSets (neutralBlocks C A D)) ↔ _
  rw [mem_pairImages]
  constructor
  · rintro ⟨x,hx,y,hy,R,hR,rfl⟩
    obtain ⟨hxi,hax⟩ := mem_inter.mp hx
    obtain ⟨hyi,hdy⟩ := mem_inter.mp hy
    obtain ⟨hxa,hxd⟩ := mem_sdiff.mp hax
    obtain ⟨hyd,hya⟩ := mem_sdiff.mp hdy
    have hxy : x ≠ y := fun h => hxd (h.symm ▸ hyd)
    obtain ⟨hRa,hRd⟩ := neutral_base_avoids C A D R hC hR
    have pa := mark_private A R hxa hya hRa
    have pd' := mark_private D R hyd hxd hRd
    have pd : Private (insert x (insert y R)) D y := by simpa [insert_comm] using pd'
    obtain ⟨reps,inside⟩ := (mem_choiceSets_iff _ (neutral_disj C A D hC) R).mp hR
    have lift (j : {j // j ≠ i}) (z : α) (hp : Private R (neutralBlocks C A D j) z) :
        Private (insert x (insert y R)) (B j.1) z := by
      refine ⟨(mem_sdiff.mp hp.1).1,fun v hv hvj => ?_⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact False.elim (disjoint_left.mp (hB j.2) hvj hxi)
      rcases mem_insert.mp hv with rfl | hv
      · exact False.elim (disjoint_left.mp (hB j.2) hvj hyi)
      · obtain ⟨k,hvk⟩ := inside v hv
        exact hp.2 v hv (mem_sdiff.mpr ⟨hvj,(mem_sdiff.mp hvk).2⟩)
    have rest : ∀ z ∈ insert x (insert y R), z ≠ x → z ≠ y →
        ∃ j, Private (insert x (insert y R)) (B j) z := by
      intro z hz hzx hzy
      have hzr := (mem_insert.mp ((mem_insert.mp hz).resolve_left hzx)).resolve_left hzy
      obtain ⟨j,hj⟩ := inside z hzr
      obtain ⟨v,hv,hp⟩ := reps j
      have eq := hp.2 z hzr hj
      exact ⟨j.1,eq.symm ▸ lift j v hp⟩
    have hxt : x ∈ insert x (insert y R) := mem_insert_self _ _
    have hyt : y ∈ insert x (insert y R) := mem_insert_of_mem (mem_insert_self _ _)
    have hit : Hits (Lists B A D) (insert x (insert y R)) := by
      intro j
      rcases j with j | j
      · by_cases h : j = i
        · exact ⟨x,hxt,h.symm ▸ hxi⟩
        · obtain ⟨z,hz,hp⟩ := reps ⟨j,h⟩
          exact ⟨z,mem_insert_of_mem (mem_insert_of_mem hz),(mem_sdiff.mp hp.1).1⟩
      · cases j
        · exact ⟨x,hxt,hxa⟩
        · exact ⟨y,hyt,hyd⟩
    exact ⟨of_shapes B A D _ hit (Or.inr ⟨i,x,y,hxt,hyt,hxy,hxi,hyi,pa,pd,rest⟩),
      x,hxt,y,hyt,hxy,hxi,hyi,pa,pd,rest⟩
  · rintro ⟨hm,x,hx,y,hy,hxy,hxi,hyi,pa,pd,rest⟩
    let R := (T.erase x).erase y
    have hinfo (z : α) (hz : z ∈ R) :
        z ∉ A ∪ D ∧ ∃ j : {j // j ≠ i}, Private T (C j) z := by
      obtain ⟨hzy,hzr⟩ := mem_erase.mp hz
      obtain ⟨hzx,hzt⟩ := mem_erase.mp hzr
      obtain ⟨hna,hnd,j,hji,hp⟩ := double_neutral B A D T hx hxi pa pd rest hzt hzx hzy
      exact ⟨by simp [hna,hnd],⟨⟨j,hji⟩,hp⟩⟩
    have hR : R ∈ choiceSets (neutralBlocks C A D) := by
      apply (mem_choiceSets_iff _ (neutral_disj C A D hC) R).mpr
      constructor
      · intro j
        obtain ⟨z,hzt,hzj⟩ := hm.1 (.inl j.1)
        have hzx : z ≠ x := fun h => disjoint_left.mp (hB j.2) hzj (h.symm ▸ hxi)
        have hzy : z ≠ y := fun h => disjoint_left.mp (hB j.2) hzj (h.symm ▸ hyi)
        have hz : z ∈ R := mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hzt⟩⟩
        obtain ⟨hn,k,hp⟩ := hinfo z hz
        have hkj : k = j := by
          apply Subtype.ext
          by_contra h
          exact disjoint_left.mp (hB h) hp.1 hzj
        subst k
        exact ⟨z,hz,mem_sdiff.mpr ⟨hzj,hn⟩,fun v hv hvj =>
          hp.2 v (mem_erase.mp (mem_erase.mp hv).2).2 (mem_sdiff.mp hvj).1⟩
      · intro z hz
        obtain ⟨hn,j,hp⟩ := hinfo z hz
        exact ⟨j,mem_sdiff.mpr ⟨hp.1,hn⟩⟩
    have hxd : x ∉ D := fun h => hxy (pd.2 x hx h)
    have hya : y ∉ A := fun h => hxy (pa.2 y hy h).symm
    exact ⟨x,mem_inter.mpr ⟨hxi,mem_sdiff.mpr ⟨pa.1,hxd⟩⟩,
      y,mem_inter.mpr ⟨hyi,mem_sdiff.mpr ⟨pd.1,hya⟩⟩,
      R,hR,subset_insert_pair_erase hx hy hxy⟩

noncomputable def overlapAllDoubled (B : ι → Finset α) (A D : Finset α) :
    Finset (Finset α) := by
  classical
  exact Finset.univ.biUnion (overlapDoubledAt B A D)

theorem mem_overlapAllDoubled_iff (B : ι → Finset α) (A D T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))  :
    T ∈ overlapAllDoubled B A D ↔ MinHit (Lists B A D) T ∧ Double B A D T := by
  classical
  unfold overlapAllDoubled
  constructor
  · intro hm
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    obtain ⟨h,x,hx,y,hy,hn,hxi,hyi,ha,hd,rest⟩ := (mem_overlapDoubledAt_iff B A D T i hB).mp hi
    exact ⟨h,i,x,y,hx,hy,hn,hxi,hyi,ha,hd,rest⟩
  · rintro ⟨h,i,x,y,hx,hy,hn,hxi,hyi,ha,hd,rest⟩
    exact mem_biUnion.mpr ⟨i,mem_univ i,(mem_overlapDoubledAt_iff B A D T i hB).mpr
      ⟨h,x,hx,y,hy,hn,hxi,hyi,ha,hd,rest⟩⟩

theorem overlapDoubledAt_disjoint (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))  :
    Pairwise fun i j => Disjoint (overlapDoubledAt B A D i) (overlapDoubledAt B A D j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro T hTi hTj
  obtain ⟨_,x,hx,y,hy,_,hxi,hyi,_,_,rest⟩ := (mem_overlapDoubledAt_iff B A D T i hB).mp hTi
  obtain ⟨_,u,hu,v,hv,huv,huj,hvj,_,_,_⟩ := (mem_overlapDoubledAt_iff B A D T j hB).mp hTj
  have hux : u ≠ x := fun h => disjoint_left.mp (hB hij) hxi (h ▸ huj)
  have huy : u ≠ y := fun h => disjoint_left.mp (hB hij) hyi (h ▸ huj)
  obtain ⟨k,hp⟩ := rest u hu hux huy
  have hkj : k = j := by
    by_contra hn
    exact disjoint_left.mp (hB hn) hp.1 huj
  subst k
  exact huv (hp.2 v hv hvj).symm

theorem overlapAllDoubled_card (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))  :
    (overlapAllDoubled B A D).card = (by
      classical
      exact ∑ i, ((B i) ∩ (A \ D)).card * ((B i) ∩ (D \ A)).card *
        ∏ j : {j // j ≠ i}, (neutralBlocks B A D j.1).card) := by
  classical
  unfold overlapAllDoubled
  rw [card_biUnion (fun i _ j _ h => overlapDoubledAt_disjoint B A D hB h)]
  exact sum_congr rfl fun i _ => overlapDoubledAt_card B A D i hB

#print axioms mem_overlapAllDoubled_iff
#print axioms overlapAllDoubled_card
end XILONAI.Transversals
