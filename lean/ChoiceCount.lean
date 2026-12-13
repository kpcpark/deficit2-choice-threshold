import Mathlib.Data.Fintype.BigOperators
import FullCover

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

abbrev Selections (B : ι → Finset α) := ∀ i, {c // c ∈ B i}

def choiceSet (B : ι → Finset α) (f : Selections B) : Finset α :=
  Finset.univ.image (fun i => (f i).val)

noncomputable def choiceSets (B : ι → Finset α) : Finset (Finset α) := by
  classical
  exact Finset.univ.image (choiceSet B)

theorem choiceSet_injective (B : ι → Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) :
    Function.Injective (choiceSet B) := by
  intro f g h
  funext i
  apply Subtype.ext
  have hf : (f i).val ∈ choiceSet B f := mem_image.mpr ⟨i,mem_univ i,rfl⟩
  rw [h] at hf
  obtain ⟨j,_,hj⟩ := mem_image.mp hf
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (disj hn) (f i).property (hj ▸ (g j).property)
  subst j
  exact hj.symm

theorem mem_choiceSets (B : ι → Finset α) (T : Finset α) :
    T ∈ choiceSets B ↔ ∃ f : Selections B, choiceSet B f = T := by
  classical
  simp [choiceSets]

theorem card_choiceSets (B : ι → Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) :
    (choiceSets B).card = ∏ i, (B i).card := by
  classical
  unfold choiceSets
  rw [card_image_of_injective _ (choiceSet_injective B disj), card_univ, Fintype.card_pi]
  simp

/-- Choice sets are exactly sets with one representative in every block
    and no selected color outside all blocks. -/
theorem mem_choiceSets_iff (B : ι → Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) (T : Finset α) :
    T ∈ choiceSets B ↔
      (∀ i, ∃ x ∈ T, Private T (B i) x) ∧ (∀ x ∈ T, ∃ i, x ∈ B i) := by
  classical
  rw [mem_choiceSets]
  constructor
  · rintro ⟨f,rfl⟩
    constructor
    · intro i
      refine ⟨(f i).val,mem_image.mpr ⟨i,mem_univ i,rfl⟩,(f i).property,?_⟩
      intro y hy hyi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have hj : j = i := by
        by_contra hn
        exact disjoint_left.mp (disj hn) (f j).property hyi
      subst j
      rfl
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i,(f i).property⟩
  · rintro ⟨rep,inside⟩
    choose f hf hp using rep
    let g : Selections B := fun i => ⟨f i,(hp i).1⟩
    refine ⟨g,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hf i
    · intro hx
      obtain ⟨i,hi⟩ := inside x hx
      exact mem_image.mpr ⟨i,mem_univ i,((hp i).2 x hx hi).symm⟩

theorem card_choiceSet (B : ι → Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (T : Finset α) (ht : T ∈ choiceSets B) : T.card = Fintype.card ι := by
  obtain ⟨hr,hi⟩ := (mem_choiceSets_iff B disj T).mp ht
  exact rep_card B T disj hr hi

/-- Removing one palette A from each block counts exactly the choices missing A. -/
theorem choiceSets_avoid (B : ι → Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) (A : Finset α)
    [DecidableEq ι] :
    choiceSets (fun i => B i \ A) =
      (choiceSets B).filter (fun T => Disjoint T A) := by
  classical
  have disj' : Pairwise fun i j => Disjoint (B i \ A) (B j \ A) :=
    fun i j h => (disj h).mono sdiff_subset sdiff_subset
  ext T
  rw [mem_filter, mem_choiceSets_iff B disj, mem_choiceSets_iff _ disj']
  constructor
  · rintro ⟨rep,hin⟩
    have hmiss : Disjoint T A := disjoint_left.mpr fun x hx hxA => by
      obtain ⟨i,hi⟩ := hin x hx
      exact (mem_sdiff.mp hi).2 hxA
    refine ⟨⟨?_,fun x hx => ?_⟩,hmiss⟩
    · intro i
      obtain ⟨x,hx,hp⟩ := rep i
      exact ⟨x,hx,(mem_sdiff.mp hp.1).1,fun y hy hyi =>
        hp.2 y hy (mem_sdiff.mpr ⟨hyi, fun h => disjoint_left.mp hmiss hy h⟩)⟩
    · obtain ⟨i,hi⟩ := hin x hx
      exact ⟨i,(mem_sdiff.mp hi).1⟩
  · rintro ⟨⟨rep,hin⟩,hmiss⟩
    constructor
    · intro i
      obtain ⟨x,hx,hp⟩ := rep i
      exact ⟨x,hx,mem_sdiff.mpr ⟨hp.1,fun h => disjoint_left.mp hmiss hx h⟩,
        fun y hy hyi => hp.2 y hy (mem_sdiff.mp hyi).1⟩
    · intro x hx
      obtain ⟨i,hi⟩ := hin x hx
      exact ⟨i,mem_sdiff.mpr ⟨hi,fun h => disjoint_left.mp hmiss hx h⟩⟩

omit [DecidableEq α] in
theorem meet_iff_not_disjoint (T A : Finset α) :
    Meet T A ↔ ¬ Disjoint T A := by
  classical
  constructor
  · rintro ⟨x,hx,ha⟩ h
    exact disjoint_left.mp h hx ha
  · intro hn
    by_contra hm
    exact hn (disjoint_left.mpr fun x ht ha => hm ⟨x,ht,ha⟩)

noncomputable def bothChoices (B : ι → Finset α) (A D : Finset α) : Finset (Finset α) := by
  classical
  exact (choiceSets B).filter (fun T => Meet T A ∧ Meet T D)

/-- The zero-exterior choices meeting both centers satisfy exact
    inclusion-exclusion, written without truncated subtraction. -/
theorem count_bothChoices [DecidableEq ι] (B : ι → Finset α) (A D : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) :
    (bothChoices B A D).card + (∏ i,(B i \ A).card) + (∏ i,(B i \ D).card) =
      (∏ i,(B i).card) + (∏ i,(B i \ (A ∪ D)).card) := by
  classical
  let S := choiceSets B
  let X := S.filter (fun T => Disjoint T A)
  let Y := S.filter (fun T => Disjoint T D)
  have he : bothChoices B A D = S \ (X ∪ Y) := by
    ext T
    simp [bothChoices, S, X, Y, meet_iff_not_disjoint]
    tauto
  have huv : X ∪ Y ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hint : X ∩ Y = (choiceSets B).filter (fun T => Disjoint T (A ∪ D)) := by
    ext T
    simp [S, X, Y, disjoint_union_right]
    tauto
  have hx : X.card = ∏ i,(B i \ A).card := by
    change ((choiceSets B).filter (fun T => Disjoint T A)).card = _
    rw [← choiceSets_avoid B disj]
    exact card_choiceSets _ (fun i j h => (disj h).mono sdiff_subset sdiff_subset)
  have hy : Y.card = ∏ i,(B i \ D).card := by
    change ((choiceSets B).filter (fun T => Disjoint T D)).card = _
    rw [← choiceSets_avoid B disj]
    exact card_choiceSets _ (fun i j h => (disj h).mono sdiff_subset sdiff_subset)
  have hav : (X ∩ Y).card = ∏ i,(B i \ (A ∪ D)).card := by
    rw [hint,← choiceSets_avoid B disj]
    exact card_choiceSets _ (fun i j h => (disj h).mono sdiff_subset sdiff_subset)
  have hs : S.card = ∏ i,(B i).card := card_choiceSets B disj
  have hpart := card_sdiff_add_card_eq_card huv
  have hinc := card_union_add_card_inter X Y
  rw [←hx,←hy,←hav,←hs,he]
  omega

/-- Both-center choices are exactly the minimal targets of size n. -/
theorem mem_bothChoices_iff (B : ι → Finset α) (A D T : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) :
    T ∈ bothChoices B A D ↔ MinHit (Lists B A D) T ∧ T.card = Fintype.card ι := by
  classical
  change T ∈ (choiceSets B).filter _ ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨h,ha,hd⟩
    obtain ⟨rep,inside⟩ := (mem_choiceSets_iff B disj T).mp h
    refine ⟨of_shapes B A D T ?_ (Or.inl ⟨rep, ?_⟩),card_choiceSet B disj T h⟩
    · intro i
      rcases i with i | i
      · obtain ⟨x,hx,hp⟩ := rep i
        exact ⟨x,hx,hp.1⟩
      · cases i
        · exact ha
        · exact hd
    · intro x hx ho
      obtain ⟨i,hi⟩ := inside x hx
      exact False.elim (ho i hi)
  · rintro ⟨hm,hc⟩
    have hr := (classify B A D T disj hm).resolve_right (fun hd => by
      have hh := double_card B A D T disj (fun j => hm.1 (.inl j)) hd
      omega)
    have hcard := regular_card_eq B A D T disj hr
    refine ⟨(mem_choiceSets_iff B disj T).mpr ⟨hr.1,?_⟩,hm.1 (.inr false),hm.1 (.inr true)⟩
    intro x hx
    by_contra! h
    have hh : x ∈ T.filter (Outside B) := mem_filter.mpr ⟨hx,h⟩
    have hp := card_pos.mpr ⟨x,hh⟩
    omega

noncomputable def oneABases (B : ι → Finset α) (A D : Finset α) : Finset (Finset α) := by
  classical
  exact (choiceSets (fun i => B i \ A)).filter (fun T => Meet T D)

theorem count_oneABases [DecidableEq ι] (B : ι → Finset α) (A D : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) :
    (oneABases B A D).card + (∏ i,(B i \ (A ∪ D)).card) =
      (∏ i,(B i \ A).card) := by
  classical
  have hb : Pairwise fun i j => Disjoint (B i \ A) (B j \ A) :=
    fun i j h => (disj h).mono sdiff_subset sdiff_subset
  have hh : oneABases B A D =
      (choiceSets (fun i => B i \ A)).filter (fun T => ¬ Disjoint T D) := by
    ext T
    simp [oneABases,meet_iff_not_disjoint]
  have hpart := card_filter_add_card_filter_not
    (s := choiceSets (fun i => B i \ A)) (fun T => Disjoint T D)
  rw [← hh, ← choiceSets_avoid _ hb] at hpart
  rw [card_choiceSets _ hb] at hpart
  rw [card_choiceSets _ (fun i j h => (hb h).mono sdiff_subset sdiff_subset)] at hpart
  have he (i : ι) : (B i \ A) \ D = B i \ (A ∪ D) := by
    ext x
    simp
    tauto
  simp only [he] at hpart
  omega

noncomputable def exteriorPalette (B : ι → Finset α) (A : Finset α) : Finset α := by
  classical
  exact A.filter (Outside B)

omit [DecidableEq α] [Fintype ι] in
@[simp] theorem mem_exteriorPalette (B : ι → Finset α) (A : Finset α) (a : α) :
    a ∈ exteriorPalette B A ↔ a ∈ A ∧ Outside B a := by
  classical
  simp [exteriorPalette]

noncomputable def oneATargets (B : ι → Finset α) (A D : Finset α) :
    Finset (Finset α) := by
  classical
  exact ((exteriorPalette B A) ×ˢ oneABases B A D).image (fun p => insert p.1 p.2)

theorem oneATargets_card (B : ι → Finset α) (A D : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) :
    (oneATargets B A D).card =
      ((exteriorPalette B A).card * (oneABases B A D).card : ℕ) := by
  classical
  have hb : Pairwise fun i j => Disjoint (B i \ A) (B j \ A) :=
    fun i j h => (disj h).mono sdiff_subset sdiff_subset
  have hi (R : Finset α) (hR : R ∈ oneABases B A D) (x : α) (hx : x ∈ R) :
      ¬ Outside B x := by
    have hh : R ∈ choiceSets (fun i => B i \ A) := (mem_filter.mp hR).1
    obtain ⟨i,hi⟩ := ((mem_choiceSets_iff _ hb R).mp hh).2 x hx
    exact fun h => h i (mem_sdiff.mp hi).1
  unfold oneATargets
  rw [card_image_of_injOn,card_product]
  intro p hp q hq he
  change insert p.1 p.2 = insert q.1 q.2 at he
  obtain ⟨hpa,hpR⟩ := mem_product.mp hp
  obtain ⟨hqa,hqR⟩ := mem_product.mp hq
  have hpout := ((mem_exteriorPalette B A _).mp hpa).2
  have hqout := ((mem_exteriorPalette B A _).mp hqa).2
  have hmem : p.1 ∈ insert q.1 q.2 := he ▸ mem_insert_self _ _
  have ha : p.1 = q.1 := (mem_insert.mp hmem).resolve_right (fun h => hi q.2 hqR p.1 h hpout)
  have heq : p.2 = q.2 := by
    have hh := congrArg (fun T : Finset α => T.erase p.1) he
    change (insert p.1 p.2).erase p.1 = (insert q.1 q.2).erase p.1 at hh
    rw [← ha] at hh
    rwa [erase_insert (fun h => hi p.2 hpR p.1 h hpout),
      erase_insert (fun h => hi q.2 hqR p.1 h hpout)] at hh
  exact Prod.ext ha heq

/-- The product above counts exactly the minimal targets whose only
    exterior color belongs to A. -/
theorem mem_oneATargets_iff (B : ι → Finset α) (A D T : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (hAD : Disjoint A D) :
    T ∈ oneATargets B A D ↔ MinHit (Lists B A D) T ∧
      ∃ a ∈ T, a ∈ A ∧ Outside B a ∧ ∀ z ∈ T, Outside B z → z = a := by
  classical
  have hb : Pairwise fun i j => Disjoint (B i \ A) (B j \ A) :=
    fun i j h => (disj h).mono sdiff_subset sdiff_subset
  constructor
  · intro hm
    obtain ⟨⟨a,R⟩,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨ha,hR⟩ := mem_product.mp hp
    obtain ⟨haA,hao⟩ := (mem_exteriorPalette B A a).mp ha
    obtain ⟨base,hitD⟩ := mem_filter.mp hR
    obtain ⟨rep,inside⟩ := (mem_choiceSets_iff _ hb R).mp base
    have nonA {z : α} (hz : z ∈ R) : z ∉ A := by
      obtain ⟨i,hi⟩ := inside z hz
      exact (mem_sdiff.mp hi).2
    have unique (z : α) (hz : z ∈ insert a R) (hzo : Outside B z) : z = a := by
      apply (mem_insert.mp hz).resolve_right
      intro hzR
      obtain ⟨i,hi⟩ := inside z hzR
      exact hzo i (mem_sdiff.mp hi).1
    have reps (i : ι) : ∃ x ∈ insert a R, Private (insert a R) (B i) x := by
      obtain ⟨x,hx,hp⟩ := rep i
      refine ⟨x,mem_insert_of_mem hx,(mem_sdiff.mp hp.1).1,fun y hy hyi => ?_⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact False.elim (hao i hyi)
      · exact hp.2 y hy (mem_sdiff.mpr ⟨hyi,nonA hy⟩)
    have hpa : Private (insert a R) A a :=
      ⟨haA,fun y hy hyA => (mem_insert.mp hy).resolve_right (fun h => nonA h hyA)⟩
    refine ⟨of_shapes B A D _ ?_ (Or.inl ⟨reps,?_⟩),
      a,mem_insert_self _ _,haA,hao,unique⟩
    · intro i
      rcases i with i | i
      · obtain ⟨x,hx,hp⟩ := reps i
        exact ⟨x,hx,hp.1⟩
      · cases i
        · exact ⟨a,mem_insert_self _ _,haA⟩
        · obtain ⟨d,hd,hdD⟩ := hitD
          exact ⟨d,mem_insert_of_mem hd,hdD⟩
    · intro z hz hzo
      exact Or.inl (unique z hz hzo ▸ hpa)
  · rintro ⟨hm,a,hat,haA,hao,unique⟩
    have reg := (classify B A D T disj hm).resolve_right (fun h => by
      obtain ⟨i,x,y,_,_,_,hx,hy,_,_,rest⟩ := h
      have hax : a ≠ x := fun h => hao i (h.symm ▸ hx)
      have hay : a ≠ y := fun h => hao i (h.symm ▸ hy)
      obtain ⟨j,hj⟩ := rest a hat hax hay
      exact hao j hj.1)
    have pa := exterior_private_A B A D T hAD reg hat haA hao
    have base : T.erase a ∈ choiceSets (fun i => B i \ A) := by
      apply (mem_choiceSets_iff _ hb _).mpr
      constructor
      · intro i
        obtain ⟨x,hx,hp⟩ := reg.1 i
        have hxa : x ≠ a := fun h => hao i (h ▸ hp.1)
        have hna : x ∉ A := fun h => hxa (pa.2 x hx h)
        exact ⟨x,mem_erase.mpr ⟨hxa,hx⟩,mem_sdiff.mpr ⟨hp.1,hna⟩,
          fun y hy hyi => hp.2 y (mem_erase.mp hy).2 (mem_sdiff.mp hyi).1⟩
      · intro x hx
        obtain ⟨hxa,hxt⟩ := mem_erase.mp hx
        have hinside : ∃ i, x ∈ B i := by
          by_contra! h
          exact hxa (unique x hxt h)
        obtain ⟨i,hi⟩ := hinside
        exact ⟨i,mem_sdiff.mpr ⟨hi,fun h => hxa (pa.2 x hxt h)⟩⟩
    obtain ⟨d,hd,hdD⟩ := hm.1 (.inr true)
    have hda : d ≠ a := fun h => disjoint_left.mp hAD haA (h ▸ hdD)
    exact mem_image.mpr ⟨(a,T.erase a),mem_product.mpr ⟨(mem_exteriorPalette B A a).mpr ⟨haA,hao⟩,
      mem_filter.mpr ⟨base,⟨d,mem_erase.mpr ⟨hda,hd⟩,hdD⟩⟩⟩,insert_erase hat⟩

theorem count_oneATargets [DecidableEq ι] (B : ι → Finset α) (A D : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) :
    (oneATargets B A D).card +
      (exteriorPalette B A).card * (∏ i,(B i \ (A ∪ D)).card) =
      (exteriorPalette B A).card * (∏ i,(B i \ A).card) := by
  rw [oneATargets_card B A D disj, ← Nat.mul_add, count_oneABases B A D disj]

#print axioms card_choiceSets
#print axioms mem_choiceSets_iff
#print axioms choiceSets_avoid
#print axioms count_bothChoices
#print axioms mem_bothChoices_iff
#print axioms count_oneABases
#print axioms oneATargets_card
#print axioms mem_oneATargets_iff
#print axioms count_oneATargets
end XILONAI.Transversals
