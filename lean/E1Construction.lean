import E1Interior

namespace XILONAI.Transversals
open Finset
set_option maxHeartbeats 1200000
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

abbrev Active (i : ι) := { j : ι // j ≠ i }
abbrev Free (i f : ι) := {j : Active i // j.1 ≠ f}

noncomputable def restrictSelection {κ : Type*} [Fintype κ]
    (B : ι → Finset α) (R : Finset α) (φ : κ → ι) : Finset α := by
  classical
  exact R.filter (fun z => ∃ j, z ∈ B (φ j))

omit [Fintype ι] [DecidableEq ι] in
theorem restrictSelection_subset {κ : Type*} [Fintype κ]
    (B : ι → Finset α) (R : Finset α) (φ : κ → ι) :
    restrictSelection B R φ ⊆ R := by
  classical
  exact filter_subset _ _

omit [Fintype ι] [DecidableEq ι] in
theorem restrictSelection_mem {κ : Type*} [Fintype κ]
    (B : ι → Finset α) (R : Finset α) (φ : κ → ι) :
    ∀ z, z ∈ restrictSelection B R φ ↔ z ∈ R ∧ ∃ j, z ∈ B (φ j) := by
  classical
  simp [restrictSelection]

theorem restrictSelection_choices {κ : Type*} [Fintype κ]
    (B : ι → Finset α) (R : Finset α) (φ : κ → ι) (inj : Function.Injective φ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hR : R ∈ choiceSets B) :
    restrictSelection B R φ ∈ choiceSets (fun j => B (φ j)) := by
  classical
  obtain ⟨rep,_⟩ := (mem_choiceSets_iff B bd R).mp hR
  apply (mem_choiceSets_iff _ (fun j k h => bd (fun e => h (inj e))) _).mpr
  refine ⟨?_,fun z hz => ((restrictSelection_mem B R φ z).mp hz).2⟩
  intro j
  obtain ⟨z,hz,hp⟩ := rep (φ j)
  exact ⟨z,(restrictSelection_mem B R φ z).mpr ⟨hz,j,hp.1⟩,hp.1,
    fun v hv hvj => hp.2 v ((restrictSelection_mem B R φ v).mp hv).1 hvj⟩

noncomputable def normalZeroRights (B : ι → Finset α) (A D : Finset α)
    (i : ι) (a : α) : Finset (Finset α) :=
  (oneABases (fun j : Active i => B j.1) A D).image (insert a)

noncomputable def specialRights (B : ι → Finset α) (A D : Finset α)
    (i f : ι) (a d0 : α) : Finset (Finset α) :=
  (choiceSets (fun j : Free i f => neutralBlocks B A D j.1.1)).image
    (fun R => insert a (insert d0 R))

noncomputable def doubleRights (B : ι → Finset α) (A D : Finset α)
    (i : ι) : Finset (Finset α) := by
  classical
  exact allDoubled (fun j : Active i => B j.1) A D

noncomputable def e1RightFamily (B : ι → Finset α) (A D : Finset α)
    (i f : ι) (a d0 : α) : Finset (Finset α) :=
  bothChoices B A D ∪ normalZeroRights B A D i a ∪ specialRights B A D i f a d0 ∪
    doubleRights B A D i

theorem cover_normalZero (B : ι → Finset α) (A D T : Finset α) (i : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (eA : exteriorPalette B A = {a}) (piv : ∀ z ∈ B i, z ∈ D → z=d0)
    (hT : T ∈ oneATargets B A D) (hw : ∃ d ∈ T, d ∈ D ∧ d ≠ d0) :
    ∃ R ∈ normalZeroRights B A D i a, R ⊆ T := by
  classical
  obtain ⟨⟨b,V⟩,hp,rfl⟩ := mem_image.mp hT
  obtain ⟨hb,hV⟩ := mem_product.mp hp
  have hba : b=a := by simpa [eA] using hb
  subst b
  have haA := ((mem_exteriorPalette B A a).mp hb).1
  let C := fun j => B j \ A
  have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => (bd h).mono sdiff_subset sdiff_subset
  have hv : V ∈ choiceSets C := (mem_filter.mp hV).1
  let W := restrictSelection C V (fun j : Active i => j.1)
  have hW := restrictSelection_choices C V (fun j : Active i => j.1)
    Subtype.val_injective cd hv
  obtain ⟨d,hdt,hdD,hdd⟩ := hw
  change d ∈ insert a V at hdt
  have hdV := (mem_insert.mp hdt).resolve_left (fun h => disjoint_left.mp hAD haA (h ▸ hdD))
  obtain ⟨j,hj⟩ := ((mem_choiceSets_iff C cd V).mp hv).2 d hdV
  have hji : j≠i := fun h => hdd (piv d (h ▸ (mem_sdiff.mp hj).1) hdD)
  have hdW : d ∈ W := (restrictSelection_mem C V _ d).mpr ⟨hdV,⟨j,hji⟩,hj⟩
  refine ⟨insert a W,mem_image.mpr ⟨W,mem_filter.mpr ⟨hW,⟨d,hdW,hdD⟩⟩,rfl⟩,?_⟩
  exact insert_subset_iff.mpr ⟨mem_insert_self _ _, fun z hz =>
    mem_insert_of_mem (restrictSelection_subset C V _ hz)⟩

theorem cover_special_construct (B : ι → Finset α) (A D T : Finset α)
    (i f : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k))
    (hdi : d0 ∈ B i) (hT : T ∈ pendentSpecial B A D i a d0) :
    ∃ R ∈ specialRights B A D i f a d0, R ⊆ T := by
  classical
  let C (j : ι) := if j=i then ({d0}:Finset α) else neutralBlocks B A D j
  change T ∈ (choiceSets C).image (insert a) at hT
  obtain ⟨V,hV,rfl⟩ := mem_image.mp hT
  have sub (j : ι) : C j ⊆ B j := by
    by_cases h : j=i
    · subst j
      simpa [C] using hdi
    · rw [show C j = neutralBlocks B A D j by simp [C,h]]
      exact sdiff_subset
  have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => (bd h).mono (sub j) (sub k)
  obtain ⟨d,hd,hp⟩ := ((mem_choiceSets_iff C cd V).mp hV).1 i
  have hdd : d=d0 := by simpa [C] using hp.1
  have hdV : d0 ∈ V := hdd ▸ hd
  let φ (j : Free i f) := j.1.1
  have eqC : (fun j : Free i f => C (φ j)) = fun j => neutralBlocks B A D j.1.1 := by
    funext j
    simp [C,φ,j.1.2]
  let W := restrictSelection C V φ
  have hh := restrictSelection_choices C V φ (fun x y h => Subtype.ext (Subtype.ext h)) cd hV
  rw [eqC] at hh
  refine ⟨insert a (insert d0 W),mem_image.mpr ⟨W,hh,rfl⟩,?_⟩
  apply insert_subset_iff.mpr
  refine ⟨mem_insert_self _ _,?_⟩
  exact insert_subset_iff.mpr ⟨mem_insert_of_mem hdV,
    fun z hz => mem_insert_of_mem (restrictSelection_subset C V φ hz)⟩

theorem cover_double_construct (B : ι → Finset α) (A D T : Finset α)
    (i : ι) (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (noAi : Disjoint (B i) A) (hT : T ∈ allDoubled B A D) :
    ∃ R ∈ doubleRights B A D i, R ⊆ T := by
  classical
  have hh : T ∈ Finset.univ.biUnion (doubledAt B A D) := hT
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
  obtain ⟨x,hx,y,hy,V,hV,rfl⟩ := (mem_pairImages _ _ _ _).mp hj
  have hji : j≠i := by
    intro he
    subst j
    exact disjoint_left.mp noAi (mem_inter.mp hx).1 (mem_inter.mp hx).2
  let j' : Active i := ⟨j,hji⟩
  let C (k : {k : ι // k≠j}) := neutralBlocks B A D k.1
  let φ (k : {k : Active i // k≠j'}) : {k : ι // k≠j} :=
    ⟨k.1.1,fun e => k.2 (Subtype.ext e)⟩
  have inj : Function.Injective φ := fun k l h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : {u : ι // u ≠ j} => x.1) h))
  have cd : Pairwise fun k l => Disjoint (C k) (C l) :=
    fun k l h => neutral_disj B A D bd (fun e => h (Subtype.ext e))
  letI : Fintype {k : ι // k≠j} := @Subtype.fintype ι (fun k => k ≠ j)
    (fun k => @instDecidableNot (k=j) (Classical.propDecidable (k=j))) _
  letI : Fintype {k : Active i // k≠j'} := @Subtype.fintype (Active i) (fun k => k ≠ j')
    (fun k => @instDecidableNot (k=j') (Classical.propDecidable (k=j'))) _
  let W := restrictSelection C V φ
  have hW := restrictSelection_choices C V φ inj cd hV
  let R := insert x (insert y W)
  have hR : R ∈ doubledAt (fun k : Active i => B k.1) A D j' :=
    (mem_pairImages _ _ _ _).mpr ⟨x,hx,y,hy,W,hW,rfl⟩
  refine ⟨R,mem_biUnion.mpr ⟨j',mem_univ j',hR⟩,?_⟩
  exact insert_subset_iff.mpr ⟨mem_insert_self _ _,insert_subset_iff.mpr ⟨
    mem_insert_of_mem (mem_insert_self _ _),fun z hz =>
      mem_insert_of_mem (mem_insert_of_mem (restrictSelection_subset C V φ hz))⟩⟩

theorem e1RightFamily_covers (B : ι → Finset α) (A D T : Finset α)
    (i f : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = ∅)
    (piv : ∀ z ∈ B i, z ∈ D → z=d0) (noAi : Disjoint (B i) A)
    (hm : MinHit (Lists B A D) T) :
    ∃ R ∈ e1RightFamily B A D i f a d0, R ⊆ T := by
  classical
  rcases minimal_count_classes B A D T bd hAD hm with h | h | h | h | h
  · exact ⟨T,by simp [e1RightFamily,h],Subset.rfl⟩
  · have hh := h
    rw [pendent_partition B A D i a d0 bd hAD hdi hdD hao haA eA] at hh
    rcases mem_union.mp hh with hns | hz
    · rcases mem_union.mp hns with hn | hs
      · have hd0 := ((mem_pendentNormal B A D T d0).mp hn).2
        obtain ⟨d,hdt,hd⟩ := hm.1 (.inr true)
        obtain ⟨R,hR,inc⟩ := cover_normalZero B A D T i a d0 bd hAD eA piv h
          ⟨d,hdt,hd,fun hh => hd0 (hh ▸ hdt)⟩
        exact ⟨R,by simp [e1RightFamily,hR],inc⟩
      · obtain ⟨R,hR,inc⟩ := cover_special_construct B A D T i f a d0 bd hdi hs
        exact ⟨R,by simp [e1RightFamily,hR],inc⟩
    · have hnot := ((mem_pendentZero B A D T d0).mp hz).2.2
      have hh : ∃ d ∈ T, d ∈ D ∧ d ≠ d0 := by
        by_contra! h
        exact hnot ⟨hdD,h⟩
      obtain ⟨R,hR,inc⟩ := cover_normalZero B A D T i a d0 bd hAD eA piv h hh
      exact ⟨R,by simp [e1RightFamily,hR],inc⟩
  · obtain ⟨_,d,_,hd,ho,_⟩ := (mem_oneATargets_iff B D A T bd hAD.symm).mp h
    have hh := (mem_exteriorPalette B D d).mpr ⟨hd,ho⟩
    rw [eD] at hh
    exact False.elim (notMem_empty _ hh)
  · obtain ⟨_,_,_,d,_,_,hd,_,ho⟩ := (mem_twoExternal_iff B A D T bd hAD).mp h
    have hh := (mem_exteriorPalette B D d).mpr ⟨hd,ho⟩
    rw [eD] at hh
    exact False.elim (notMem_empty _ hh)
  · obtain ⟨R,hR,inc⟩ := cover_double_construct B A D T i bd hAD noAi h
    exact ⟨R,by simp [e1RightFamily,hR],inc⟩

theorem card_except {β : Type*} [Fintype β] [DecidableEq β] (i : β)
    [Fintype {j : β // j ≠ i}] :
    Fintype.card {j : β // j ≠ i} = Fintype.card β-1 := by
  classical
  rw [Fintype.card_subtype]
  rw [show (Finset.univ.filter fun j : β => j ≠ i) = Finset.univ.erase i by ext j; simp]
  simp

theorem card_free (i f : ι) (hfi : f ≠ i) :
    Fintype.card (Free i f) = Fintype.card ι - 1 - 1 := by
  classical
  let f' : Active i := ⟨f,hfi⟩
  have hh : Fintype.card (Free i f) = Fintype.card {j : Active i // j ≠ f'} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun j =>
      ⟨fun h k => h (congrArg Subtype.val k),fun h k => h (Subtype.ext k)⟩)
  rw [hh,card_except f',card_except i]

theorem e1RightFamily_size (B : ι → Finset α) (A D R : Finset α) (i f : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hfi : f ≠ i) (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hn : 2 ≤ Fintype.card ι) (hR : R ∈ e1RightFamily B A D i f a d0) :
    R.card = Fintype.card ι := by
  classical
  simp only [e1RightFamily,mem_union] at hR
  have bd' : Pairwise fun j k : Active i => Disjoint (B j.1) (B k.1) :=
    fun j k h => bd (fun e => h (Subtype.ext e))
  rcases hR with ((ht | ht) | ht) | ht
  · exact card_choiceSet B bd R (mem_filter.mp ht).1
  · change R ∈ (oneABases (fun j : Active i => B j.1) A D).image (insert a) at ht
    obtain ⟨T,hbase,he⟩ := mem_image.mp ht
    subst R
    unfold oneABases at hbase
    let C : Active i → Finset α := fun j => B j.1 \ A
    have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
      fun j k h => (bd' h).mono sdiff_subset sdiff_subset
    have hT : T ∈ choiceSets C := (mem_filter.mp hbase).1
    have ha : a ∉ T := by
      intro h
      obtain ⟨j,hj⟩ := ((mem_choiceSets_iff C cd T).mp hT).2 a h
      exact (mem_sdiff.mp hj).2 haA
    change (insert a T).card = _
    rw [card_insert_of_notMem ha,card_choiceSet C cd T hT,card_except i]
    omega
  · change R ∈ (choiceSets (fun j : Free i f => neutralBlocks B A D j.1.1)).image
      (fun X => insert a (insert d0 X)) at ht
    obtain ⟨T,hbase,he⟩ := mem_image.mp ht
    subst R
    let C : Free i f → Finset α := fun j => neutralBlocks B A D j.1.1
    have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
      fun j k h => neutral_disj B A D bd (fun e => h (Subtype.ext (Subtype.ext e)))
    have inside := ((mem_choiceSets_iff C cd T).mp hbase).2
    have ha : a ∉ T := by
      intro hz
      obtain ⟨j,hj⟩ := inside a hz
      change a ∈ B j.1.1 \ (A ∪ D) at hj
      exact hao j.1.1 (mem_sdiff.mp hj).1
    have hd : d0 ∉ T := by
      intro hz
      obtain ⟨j,hj⟩ := inside d0 hz
      change d0 ∈ B j.1.1 \ (A ∪ D) at hj
      exact (mem_sdiff.mp hj).2 (mem_union_right A hdD)
    have had : a ≠ d0 := fun h => hao i (h.symm ▸ hdi)
    have hax : a ∉ insert d0 T := by simp [had,ha]
    change (insert a (insert d0 T)).card = _
    rw [card_insert_of_notMem hax,card_insert_of_notMem hd,card_choiceSet C cd T hbase,
      card_free i f hfi]
    omega
  · have hh : R ∈ allDoubled (fun j : Active i => B j.1) A D := ht
    obtain ⟨hm,hd⟩ := (mem_allDoubled_iff _ A D R bd' hAD).mp hh
    have hc := double_card _ A D R bd' (fun j => hm.1 (.inl j)) hd
    rw [card_except i] at hc
    omega

theorem e1RightFamily_card_le (B : ι → Finset α) (A D : Finset α)
    (i f : ι) (a d0 : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hfi : f ≠ i) (hn : Fintype.card ι = m+2)
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+1)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (z0 : (B i ∩ A).card = 0)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1) :
    ((e1RightFamily B A D i f a d0).card:ℝ) ≤ XILONAI.SpecialProfiles.U m := by
  classical
  have act : Fintype.card (Active i) = m+1 := by rw [card_except i,hn]; omega
  have free : Fintype.card (Free i f) = m := by rw [card_free i f hfi,hn]; omega
  let C (j : Active i) := B j.1
  have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => bd (fun e => h (Subtype.ext e))
  have hN0 := count_oneABases C A D cd
  have hN1 : (normalZeroRights B A D i a).card ≤ (oneABases C A D).card := card_image_le
  have ha (j : Active i) : (C j \ A).card = m+1 := aS j.1 j.2
  have hr (j : Active i) : (C j \ (A ∪ D)).card = m := rS j.1 j.2
  simp only [ha,hr,prod_const,card_univ,act] at hN0
  have hNR := congrArg (fun n : ℕ => (n:ℝ)) hN0
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hNR
  have hNL : ((normalZeroRights B A D i a).card:ℝ) ≤
      ((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1) := by
    have hh : ((normalZeroRights B A D i a).card:ℝ) ≤ (oneABases C A D).card := by exact_mod_cast hN1
    linarith
  let G (j : Free i f) := neutralBlocks B A D j.1.1
  have gd : Pairwise fun j k => Disjoint (G j) (G k) :=
    fun j k h => neutral_disj B A D bd (fun e => h (Subtype.ext (Subtype.ext e)))
  have hb (j : Free i f) : (G j).card = m := rS j.1.1 j.1.2
  have hS0 : (specialRights B A D i f a d0).card ≤ m^m := by
    calc
      _ ≤ (choiceSets G).card := card_image_le
      _ = _ := by rw [card_choiceSets G gd]; simp [hb,free]
  have hD0 : (doubleRights B A D i).card = (m+1)*m^m := by
    change (allDoubled C A D).card = _
    unfold allDoubled
    rw [card_biUnion (fun j _ k _ h => doubledAt_disjoint C A D cd hAD h)]
    have ht (j : Active i) : (doubledAt C A D j).card = m^m := by
      have ha' : (C j ∩ A).card = 1 := aMark j.1 j.2
      have hd' : (C j ∩ D).card = 1 := dMark j.1 j.2
      rw [doubledAt_card C A D j cd hAD,ha',hd',one_mul,one_mul]
      have hprod [Fintype {k : Active i // k ≠ j}] :
          (∏ k : {k : Active i // k ≠ j},(neutralBlocks C A D k.1).card) = m^m := by
        have hrr (k : {k : Active i // k ≠ j}) : (neutralBlocks C A D k.1).card = m :=
          rS k.1.1 k.1.2
        simp only [hrr,prod_const,card_univ,card_except j,act,Nat.add_sub_cancel]
      exact @hprod (@Subtype.fintype (Active i) (fun k => k ≠ j)
        (fun k => @instDecidableNot (k=j) (Classical.propDecidable (k=j))) _)
    simp [ht,act]
  obtain ⟨hF,_⟩ := pendent_forced_and_doubled B A D i m bd hAD hn bs a0 aS dS r0 rS z0 aMark dMark
  have hS : ((specialRights B A D i f a d0).card:ℝ) ≤ (m:ℝ)^m := by exact_mod_cast hS0
  have hD : ((doubleRights B A D i).card:ℝ) = ((m:ℝ)+1)*(m:ℝ)^m := by exact_mod_cast hD0
  have hsum : (e1RightFamily B A D i f a d0).card ≤
      (bothChoices B A D).card + (normalZeroRights B A D i a).card +
      (specialRights B A D i f a d0).card + (doubleRights B A D i).card := by
    unfold e1RightFamily
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  have hsumR : ((e1RightFamily B A D i f a d0).card:ℝ) ≤
      ((bothChoices B A D).card:ℝ) + ((normalZeroRights B A D i a).card:ℝ) +
      ((specialRights B A D i f a d0).card:ℝ) + ((doubleRights B A D i).card:ℝ) := by
    exact_mod_cast hsum
  rw [hF,hD] at hsumR
  calc
    _ ≤ _ := hsumR
    _ ≤ (((m:ℝ)+2)^(m+2) - ((m:ℝ)+2)*((m:ℝ)+1)^(m+1) - ((m:ℝ)+1)^(m+2) +
      ((m:ℝ)+1)*(m:ℝ)^(m+1)) + (((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)) +
      (m:ℝ)^m + ((m:ℝ)+1)*(m:ℝ)^m := by linarith only [hNL,hS]
    _ = _ := by
      unfold XILONAI.SpecialProfiles.U
      simp only [pow_add,pow_one]
      ring

/-- The explicit fixed-coordinate construction is an optimal
    E₁ cover. This is a result for the specified profile, not all type C. -/
theorem e1RightFamily_optimal (B : ι → Finset α) (A D : Finset α)
    (i f : ι) (a d0 : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hfi : f ≠ i) (hdi : d0 ∈ B i) (hdD : d0 ∈ D)
    (hao : Outside B a) (haA : a ∈ A)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = ∅)
    (piv : ∀ z ∈ B i, z ∈ D → z=d0) (noAi : Disjoint (B i) A)
    (hs : 4 ≤ m) (hn : Fintype.card ι = m+2)
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+1)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (z0 : (B i ∩ A).card = 0)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1) :
    let S := e1RightFamily B A D i f a d0
    ((S.card:ℝ) = XILONAI.SpecialProfiles.U m) ∧
    (∀ R ∈ S, R.card = Fintype.card ι) ∧
    (∀ T, MinHit (Lists B A D) T → ∃ R ∈ S, R ⊆ T) := by
  dsimp only
  have size := e1RightFamily_size B A D
  have hC : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ e1RightFamily B A D i f a d0, R ⊆ T :=
    fun T h => e1RightFamily_covers B A D T i f a d0 bd hAD hdi hdD hao haA eA eD piv noAi h
  have hS : ∀ R ∈ e1RightFamily B A D i f a d0, R.card = Fintype.card ι :=
    fun R h => size R i f a d0 bd hAD hfi hdi hdD hao haA (by omega) h
  refine ⟨le_antisymm ?_ ?_,hS,hC⟩
  · exact e1RightFamily_card_le B A D i f a d0 m bd hAD hfi hn bs a0 aS dS r0 rS z0 aMark dMark
  · exact pendent_cover_from_incidence B A D i a d0 m bd hAD hdi hdD hao haA hs hn eA
      (by simp [eD]) bs a0 aS dS r0 rS z0 aMark dMark piv _ hS hC

#print axioms cover_normalZero
#print axioms cover_special_construct
#print axioms cover_double_construct
#print axioms e1RightFamily_covers
#print axioms e1RightFamily_size
#print axioms e1RightFamily_card_le
#print axioms e1RightFamily_optimal
end XILONAI.Transversals
