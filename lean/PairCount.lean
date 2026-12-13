import ChoiceCount

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α]

def pairImages (P Q : Finset α) (S : Finset (Finset α)) : Finset (Finset α) :=
  (P ×ˢ (Q ×ˢ S)).image (fun t => insert t.1 (insert t.2.1 t.2.2))

theorem mem_pairImages (P Q : Finset α) (S : Finset (Finset α)) (T : Finset α) :
    T ∈ pairImages P Q S ↔
      ∃ x ∈ P, ∃ y ∈ Q, ∃ R ∈ S, insert x (insert y R) = T := by
  constructor
  · intro h
    obtain ⟨⟨x,y,R⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨hx,hp⟩ := mem_product.mp hp
    obtain ⟨hy,hR⟩ := mem_product.mp hp
    exact ⟨x,hx,y,hy,R,hR,he⟩
  · rintro ⟨x,hx,y,hy,R,hR,he⟩
    exact mem_image.mpr ⟨(x,y,R),mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hR⟩⟩,he⟩

theorem pairImages_card (P Q : Finset α) (S : Finset (Finset α))
    (hPQ : Disjoint P Q) (hS : ∀ R ∈ S, Disjoint R P ∧ Disjoint R Q) :
    (pairImages P Q S).card = P.card * Q.card * S.card := by
  unfold pairImages
  rw [card_image_of_injOn,card_product,card_product,mul_assoc]
  rintro ⟨x,y,R⟩ ht ⟨a,b,V⟩ hu he
  change insert x (insert y R) = insert a (insert b V) at he
  obtain ⟨hx,ht'⟩ := mem_product.mp ht
  obtain ⟨hy,hR⟩ := mem_product.mp ht'
  obtain ⟨ha,hu'⟩ := mem_product.mp hu
  obtain ⟨hb,hV⟩ := mem_product.mp hu'
  have hxa : x = a := by
    have hm : x ∈ insert a (insert b V) := by rw [← he]; exact mem_insert_self _ _
    rcases mem_insert.mp hm with h | h
    · exact h
    rcases mem_insert.mp h with hh | hh
    · exact False.elim (disjoint_left.mp hPQ hx (hh.symm ▸ hb))
    · exact False.elim (disjoint_left.mp (hS V hV).1 hh hx)
  have hyb : y = b := by
    have hm : y ∈ insert a (insert b V) := by
      rw [← he]
      exact mem_insert_of_mem (mem_insert_self _ _)
    rcases mem_insert.mp hm with h | h
    · exact False.elim (disjoint_left.mp hPQ (h.symm ▸ ha) hy)
    rcases mem_insert.mp h with hh | hh
    · exact hh
    · exact False.elim (disjoint_left.mp (hS V hV).2 hh hy)
  subst a
  subst b
  have hxy : x ≠ y := fun h => disjoint_left.mp hPQ hx (h.symm ▸ hy)
  have hxR : x ∉ R := fun h => disjoint_left.mp (hS R hR).1 h hx
  have hxV : x ∉ V := fun h => disjoint_left.mp (hS V hV).1 h hx
  have hyR : y ∉ R := fun h => disjoint_left.mp (hS R hR).2 h hy
  have hyV : y ∉ V := fun h => disjoint_left.mp (hS V hV).2 h hy
  have e1 := congrArg (fun T : Finset α => T.erase x) he
  change (insert x (insert y R)).erase x = (insert x (insert y V)).erase x at e1
  rw [erase_insert (by simp [hxy,hxR]),erase_insert (by simp [hxy,hxV])] at e1
  have e2 := congrArg (fun T : Finset α => T.erase y) e1
  change (insert y R).erase y = (insert y V).erase y at e2
  rw [erase_insert hyR,erase_insert hyV] at e2
  exact Prod.ext rfl (Prod.ext rfl e2)

theorem subset_insert_pair_erase {T : Finset α} {x y : α}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    insert x (insert y ((T.erase x).erase y)) = T := by
  rw [insert_erase (mem_erase.mpr ⟨hxy.symm,hy⟩),insert_erase hx]

variable [Fintype ι]

def neutralBlocks (B : ι → Finset α) (A D : Finset α) : ι → Finset α :=
  fun i => B i \ (A ∪ D)

omit [Fintype ι] in
theorem neutral_disj (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    Pairwise fun i j => Disjoint (neutralBlocks B A D i) (neutralBlocks B A D j) :=
  fun _ _ h => (hB h).mono sdiff_subset sdiff_subset

theorem neutral_base_avoids (B : ι → Finset α) (A D R : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hR : R ∈ choiceSets (neutralBlocks B A D)) :
    Disjoint R A ∧ Disjoint R D := by
  have hinside := ((mem_choiceSets_iff _ (neutral_disj B A D hB) R).mp hR).2
  have hh (z : α) (hz : z ∈ R) : z ∉ A ∪ D := by
    obtain ⟨j,hj⟩ := hinside z hz
    exact (mem_sdiff.mp hj).2
  exact ⟨disjoint_left.mpr fun z hz hA => hh z hz (mem_union_left _ hA),
    disjoint_left.mpr fun z hz hD => hh z hz (mem_union_right _ hD)⟩

noncomputable def twoExternal (B : ι → Finset α) (A D : Finset α) : Finset (Finset α) :=
  pairImages (exteriorPalette B A) (exteriorPalette B D) (choiceSets (neutralBlocks B A D))

theorem twoExternal_card (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D) :
    (twoExternal B A D).card = (exteriorPalette B A).card * (exteriorPalette B D).card *
      ∏ j,(neutralBlocks B A D j).card := by
  have subA : exteriorPalette B A ⊆ A := fun x hx => ((mem_exteriorPalette B A x).mp hx).1
  have subD : exteriorPalette B D ⊆ D := fun x hx => ((mem_exteriorPalette B D x).mp hx).1
  unfold twoExternal
  rw [pairImages_card _ _ _ (hAD.mono subA subD),card_choiceSets _ (neutral_disj B A D hB)]
  intro R hR
  obtain ⟨ha,hd⟩ := neutral_base_avoids B A D R hB hR
  exact ⟨ha.mono_right subA,hd.mono_right subD⟩

noncomputable def doubledAt (B : ι → Finset α) (A D : Finset α) (i : ι) :
    Finset (Finset α) := by
  classical
  exact pairImages (B i ∩ A) (B i ∩ D)
    (choiceSets (fun j : {j // j ≠ i} => neutralBlocks B A D j.1))

theorem doubledAt_card (B : ι → Finset α) (A D : Finset α) (i : ι)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D) :
    (doubledAt B A D i).card = ((B i) ∩ A).card * ((B i) ∩ D).card *
      (by classical exact ∏ j : {j // j ≠ i}, (neutralBlocks B A D j.1).card) := by
  classical
  let C (j : {j // j ≠ i}) := B j.1
  have hC : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => hB (fun e => h (Subtype.ext e))
  unfold doubledAt
  have h := pairImages_card (B i ∩ A) (B i ∩ D) (choiceSets (neutralBlocks C A D))
    (hAD.mono inter_subset_right inter_subset_right) (fun R hR => by
      obtain ⟨ha,hd⟩ := neutral_base_avoids C A D R hC hR
      exact ⟨ha.mono_right inter_subset_right,hd.mono_right inter_subset_right⟩)
  change _ = _ at h
  rw [card_choiceSets _ (neutral_disj C A D hC)] at h
  exact h

theorem mark_private (A R : Finset α) {a d : α}
    (ha : a ∈ A) (hd : d ∉ A) (hR : Disjoint R A) :
    Private (insert a (insert d R)) A a := by
  refine ⟨ha,fun z hz hza => ?_⟩
  rcases mem_insert.mp hz with h | h
  · exact h
  rcases mem_insert.mp h with h | h
  · exact False.elim (hd (h ▸ hza))
  · exact False.elim (disjoint_left.mp hR h hza)

theorem mem_twoExternal_iff (B : ι → Finset α) (A D T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D) :
    T ∈ twoExternal B A D ↔ MinHit (Lists B A D) T ∧
      ∃ a ∈ T, ∃ d ∈ T, a ∈ A ∧ d ∈ D ∧ Outside B a ∧ Outside B d := by
  classical
  unfold twoExternal
  rw [mem_pairImages]
  constructor
  · rintro ⟨a,ha,d,hd,R,hR,rfl⟩
    obtain ⟨haA,hao⟩ := (mem_exteriorPalette B A a).mp ha
    obtain ⟨hdD,hdo⟩ := (mem_exteriorPalette B D d).mp hd
    obtain ⟨avoidA,avoidD⟩ := neutral_base_avoids B A D R hB hR
    have pa := mark_private A R haA (fun h => disjoint_left.mp hAD h hdD) avoidA
    have pd' := mark_private D R hdD (fun h => disjoint_left.mp hAD haA h) avoidD
    have pd : Private (insert a (insert d R)) D d := by simpa [insert_comm] using pd'
    have hrep := ((mem_choiceSets_iff _ (neutral_disj B A D hB) R).mp hR).1
    have hinside := ((mem_choiceSets_iff _ (neutral_disj B A D hB) R).mp hR).2
    have reps (j : ι) : ∃ z ∈ insert a (insert d R), Private (insert a (insert d R)) (B j) z := by
      obtain ⟨z,hz,hp⟩ := hrep j
      refine ⟨z,mem_insert_of_mem (mem_insert_of_mem hz),(mem_sdiff.mp hp.1).1,fun v hv hvj => ?_⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact False.elim (hao j hvj)
      rcases mem_insert.mp hv with rfl | hv
      · exact False.elim (hdo j hvj)
      · have hvn : v ∉ A ∪ D := fun hh => by
          obtain ⟨k,hvk⟩ := hinside v hv
          exact (mem_sdiff.mp hvk).2 hh
        exact hp.2 v hv (mem_sdiff.mpr ⟨hvj,hvn⟩)
    refine ⟨of_shapes B A D _ ?_ (Or.inl ⟨reps,?_⟩),
      a,mem_insert_self _ _,d,mem_insert_of_mem (mem_insert_self _ _),haA,hdD,hao,hdo⟩
    · intro j
      rcases j with j | j
      · obtain ⟨z,hz,hp⟩ := reps j
        exact ⟨z,hz,hp.1⟩
      · cases j
        · exact ⟨a,mem_insert_self _ _,haA⟩
        · exact ⟨d,mem_insert_of_mem (mem_insert_self _ _),hdD⟩
    · intro z hz hzo
      rcases mem_insert.mp hz with rfl | hz
      · exact Or.inl pa
      rcases mem_insert.mp hz with rfl | hz
      · exact Or.inr pd
      obtain ⟨j,hj⟩ := hinside z hz
      exact False.elim (hzo j (mem_sdiff.mp hj).1)
  · rintro ⟨hm,a,hat,d,hdt,haA,hdD,hao,hdo⟩
    have had : a ≠ d := fun h => disjoint_left.mp hAD haA (h.symm ▸ hdD)
    have reg := (classify B A D T hB hm).resolve_right (fun h => by
      obtain ⟨j,x,y,_,_,_,hx,hy,_,_,rest⟩ := h
      have hax : a ≠ x := fun h => hao j (h.symm ▸ hx)
      have hay : a ≠ y := fun h => hao j (h.symm ▸ hy)
      obtain ⟨k,hk⟩ := rest a hat hax hay
      exact hao k hk.1)
    have pa := exterior_private_A B A D T hAD reg hat haA hao
    have pd := exterior_private_D B A D T hAD reg hdt hdD hdo
    let R := (T.erase a).erase d
    have neutral (z : α) (hz : z ∈ R) : z ∉ A ∪ D := by
      obtain ⟨hzd,hzr⟩ := mem_erase.mp hz
      obtain ⟨hza,hzt⟩ := mem_erase.mp hzr
      simp only [mem_union,not_or]
      exact ⟨fun h => hza (pa.2 z hzt h),fun h => hzd (pd.2 z hzt h)⟩
    have base : R ∈ choiceSets (neutralBlocks B A D) := by
      apply (mem_choiceSets_iff _ (neutral_disj B A D hB) R).mpr
      constructor
      · intro j
        obtain ⟨z,hz,hp⟩ := reg.1 j
        have hza : z ≠ a := fun h => hao j (h ▸ hp.1)
        have hzd : z ≠ d := fun h => hdo j (h ▸ hp.1)
        have hzr : z ∈ R := mem_erase.mpr ⟨hzd,mem_erase.mpr ⟨hza,hz⟩⟩
        exact ⟨z,hzr,mem_sdiff.mpr ⟨hp.1,neutral z hzr⟩,fun v hv hvi =>
          hp.2 v (mem_erase.mp (mem_erase.mp hv).2).2 (mem_sdiff.mp hvi).1⟩
      · intro z hz
        obtain ⟨hzd,hzr⟩ := mem_erase.mp hz
        obtain ⟨hza,hzt⟩ := mem_erase.mp hzr
        have h : ∃ j, z ∈ B j := by
          by_contra! h
          rcases reg.2 z hzt h with hp | hp
          · exact hza (pa.2 z hzt hp.1)
          · exact hzd (pd.2 z hzt hp.1)
        obtain ⟨j,hj⟩ := h
        exact ⟨j,mem_sdiff.mpr ⟨hj,neutral z hz⟩⟩
    exact ⟨a,(mem_exteriorPalette B A a).mpr ⟨haA,hao⟩,
      d,(mem_exteriorPalette B D d).mpr ⟨hdD,hdo⟩,
      R,base,subset_insert_pair_erase hat hdt had⟩

def DoubledIn (B : ι → Finset α) (A D : Finset α) (i : ι) (T : Finset α) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ x ∈ B i ∧ y ∈ B i ∧
    Private T A x ∧ Private T D y ∧
    ∀ z ∈ T, z ≠ x → z ≠ y → ∃ j, Private T (B j) z

theorem mem_doubledAt_iff (B : ι → Finset α) (A D T : Finset α) (i : ι)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D) :
    T ∈ doubledAt B A D i ↔ MinHit (Lists B A D) T ∧ DoubledIn B A D i T := by
  classical
  let C (j : {j // j ≠ i}) := B j.1
  have hC : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => hB (fun e => h (Subtype.ext e))
  change T ∈ pairImages (B i ∩ A) (B i ∩ D) (choiceSets (neutralBlocks C A D)) ↔ _
  rw [mem_pairImages]
  constructor
  · rintro ⟨x,hx,y,hy,R,hR,rfl⟩
    obtain ⟨hxi,hxa⟩ := mem_inter.mp hx
    obtain ⟨hyi,hyd⟩ := mem_inter.mp hy
    have hxy : x ≠ y := fun h => disjoint_left.mp hAD hxa (h.symm ▸ hyd)
    obtain ⟨hRa,hRd⟩ := neutral_base_avoids C A D R hC hR
    have pa := mark_private A R hxa (fun h => disjoint_left.mp hAD h hyd) hRa
    have pd' := mark_private D R hyd (fun h => disjoint_left.mp hAD hxa h) hRd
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
    exact ⟨x,mem_inter.mpr ⟨hxi,pa.1⟩,y,mem_inter.mpr ⟨hyi,pd.1⟩,
      R,hR,subset_insert_pair_erase hx hy hxy⟩

noncomputable def allDoubled (B : ι → Finset α) (A D : Finset α) :
    Finset (Finset α) := by
  classical
  exact Finset.univ.biUnion (doubledAt B A D)

theorem mem_allDoubled_iff (B : ι → Finset α) (A D T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D) :
    T ∈ allDoubled B A D ↔ MinHit (Lists B A D) T ∧ Double B A D T := by
  classical
  unfold allDoubled
  constructor
  · intro hm
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    obtain ⟨h,x,hx,y,hy,hn,hxi,hyi,ha,hd,rest⟩ := (mem_doubledAt_iff B A D T i hB hAD).mp hi
    exact ⟨h,i,x,y,hx,hy,hn,hxi,hyi,ha,hd,rest⟩
  · rintro ⟨h,i,x,y,hx,hy,hn,hxi,hyi,ha,hd,rest⟩
    exact mem_biUnion.mpr ⟨i,mem_univ i,(mem_doubledAt_iff B A D T i hB hAD).mpr
      ⟨h,x,hx,y,hy,hn,hxi,hyi,ha,hd,rest⟩⟩

theorem doubledAt_disjoint (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D) :
    Pairwise fun i j => Disjoint (doubledAt B A D i) (doubledAt B A D j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro T hTi hTj
  obtain ⟨_,x,hx,y,hy,_,hxi,hyi,_,_,rest⟩ := (mem_doubledAt_iff B A D T i hB hAD).mp hTi
  obtain ⟨_,u,hu,v,hv,huv,huj,hvj,_,_,_⟩ := (mem_doubledAt_iff B A D T j hB hAD).mp hTj
  have hux : u ≠ x := fun h => disjoint_left.mp (hB hij) hxi (h ▸ huj)
  have huy : u ≠ y := fun h => disjoint_left.mp (hB hij) hyi (h ▸ huj)
  obtain ⟨k,hp⟩ := rest u hu hux huy
  have hkj : k = j := by
    by_contra hn
    exact disjoint_left.mp (hB hn) hp.1 huj
  subst k
  exact huv (hp.2 v hv hvj).symm

theorem allDoubled_card (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D) :
    (allDoubled B A D).card = (by
      classical
      exact ∑ i, ((B i) ∩ A).card * ((B i) ∩ D).card *
        ∏ j : {j // j ≠ i}, (neutralBlocks B A D j.1).card) := by
  classical
  unfold allDoubled
  rw [card_biUnion (fun i _ j _ h => doubledAt_disjoint B A D hB hAD h)]
  exact sum_congr rfl fun i _ => doubledAt_card B A D i hB hAD

theorem hits_swap_centers (B : ι → Finset α) (A D T : Finset α) :
    Hits (Lists B A D) T → Hits (Lists B D A) T := by
  intro h i
  rcases i with i | i
  · exact h (.inl i)
  · cases i
    · exact h (.inr true)
    · exact h (.inr false)

theorem minimal_swap_centers (B : ι → Finset α) (A D T : Finset α) :
    MinHit (Lists B A D) T → MinHit (Lists B D A) T :=
  fun h => ⟨hits_swap_centers B A D T h.1,
    fun x hx hxhit => h.2 x hx (hits_swap_centers B D A (T.erase x) hxhit)⟩

theorem minimal_count_classes (B : ι → Finset α) (A D T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (hm : MinHit (Lists B A D) T) :
    T ∈ bothChoices B A D ∨ T ∈ oneATargets B A D ∨ T ∈ oneATargets B D A ∨
      T ∈ twoExternal B A D ∨ T ∈ allDoubled B A D := by
  classical
  rcases classify B A D T hB hm with reg | hd
  · by_cases he : ∃ a ∈ T, Outside B a
    · obtain ⟨a,hat,hao⟩ := he
      rcases reg.2 a hat hao with pa | pd
      · by_cases hu : ∀ z ∈ T, Outside B z → z = a
        · exact Or.inr (Or.inl ((mem_oneATargets_iff B A D T hB hAD).mpr
            ⟨hm,a,hat,pa.1,hao,hu⟩))
        · push_neg at hu
          obtain ⟨d,hdt,hdo,hda⟩ := hu
          have hdD := ((reg.2 d hdt hdo).resolve_left (fun h => hda (pa.2 d hdt h.1))).1
          exact Or.inr (Or.inr (Or.inr (Or.inl ((mem_twoExternal_iff B A D T hB hAD).mpr
            ⟨hm,a,hat,d,hdt,pa.1,hdD,hao,hdo⟩))))
      · by_cases hu : ∀ z ∈ T, Outside B z → z = a
        · exact Or.inr (Or.inr (Or.inl ((mem_oneATargets_iff B D A T hB hAD.symm).mpr
            ⟨minimal_swap_centers B A D T hm,a,hat,pd.1,hao,hu⟩)))
        · push_neg at hu
          obtain ⟨d,hdt,hdo,hda⟩ := hu
          have hdA := ((reg.2 d hdt hdo).resolve_right (fun h => hda (pd.2 d hdt h.1))).1
          exact Or.inr (Or.inr (Or.inr (Or.inl ((mem_twoExternal_iff B A D T hB hAD).mpr
            ⟨hm,d,hdt,a,hat,hdA,pd.1,hdo,hao⟩))))
    · have hEmpty : T.filter (Outside B) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact he ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
      have hc := regular_card_eq B A D T hB reg
      rw [hEmpty,card_empty,zero_add] at hc
      exact Or.inl ((mem_bothChoices_iff B A D T hB).mpr ⟨hm,hc⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((mem_allDoubled_iff B A D T hB hAD).mpr ⟨hm,hd⟩))))

#print axioms pairImages_card
#print axioms twoExternal_card
#print axioms doubledAt_card
#print axioms mem_twoExternal_iff
#print axioms mem_doubledAt_iff
#print axioms mem_allDoubled_iff
#print axioms allDoubled_card
#print axioms minimal_count_classes
end XILONAI.Transversals
