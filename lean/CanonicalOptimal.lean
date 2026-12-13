import TwoPivot

namespace XILONAI.Transversals
open Finset
set_option maxHeartbeats 1200000
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

noncomputable def canonicalRights (B : ι → Finset α) (A D : Finset α)
    (a d : ι → α) (f : ι → ι) : Finset (Finset α) :=
  bothChoices B A D ∪ Finset.univ.biUnion (fun j => specialRights B A D j (f j) (a j) (d j))

theorem canonical_cover_witness (B : ι → Finset α) (A D T : Finset α)
    (a d : ι → α) (f : ι → ι)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (as : ∀ j, B j ∩ A = {a j}) (ds : ∀ j, B j ∩ D = {d j})
    (ea : exteriorPalette B A = ∅) (ed : exteriorPalette B D = ∅)
    (hm : MinHit (Lists B A D) T) :
    ∃ R ∈ canonicalRights B A D a d f, R ⊆ T := by
  classical
  rcases minimal_count_classes B A D T bd hAD hm with h | h | h | h | h
  · exact ⟨T,mem_union_left _ h,Subset.rfl⟩
  · obtain ⟨_,x,_,hx,ho,_⟩ := (mem_oneATargets_iff B A D T bd hAD).mp h
    have hh := (mem_exteriorPalette B A x).mpr ⟨hx,ho⟩
    rw [ea] at hh
    exact False.elim (notMem_empty _ hh)
  · obtain ⟨_,x,_,hx,ho,_⟩ := (mem_oneATargets_iff B D A T bd hAD.symm).mp h
    have hh := (mem_exteriorPalette B D x).mpr ⟨hx,ho⟩
    rw [ed] at hh
    exact False.elim (notMem_empty _ hh)
  · obtain ⟨_,x,_,_,_,hx,_,ho,_⟩ := (mem_twoExternal_iff B A D T bd hAD).mp h
    have hh := (mem_exteriorPalette B A x).mpr ⟨hx,ho⟩
    rw [ea] at hh
    exact False.elim (notMem_empty _ hh)
  · have hb : T ∈ Finset.univ.biUnion (doubledAt B A D) := h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    obtain ⟨x,hx,y,hy,V,hV,rfl⟩ := (mem_pairImages _ _ _ _).mp hj
    have hxa : x=a j := by simpa [as j] using hx
    have hyd : y=d j := by simpa [ds j] using hy
    subst x
    subst y
    let C (k : Active j) := neutralBlocks B A D k.1
    let φ (k : Free j (f j)) : Active j := k.1
    let FI : Fintype (Free j (f j)) := inferInstance
    letI : Fintype (Active j) := @Subtype.fintype ι (fun k => k ≠ j)
      (fun k => @instDecidableNot (k=j) (Classical.propDecidable (k=j))) _
    letI : Fintype (Free j (f j)) := FI
    have cd : Pairwise fun x y => Disjoint (C x) (C y) :=
      fun x y h => neutral_disj B A D bd (fun he => h (Subtype.ext he))
    let W := restrictSelection C V φ
    have hw := restrictSelection_choices C V φ Subtype.val_injective cd hV
    let R := insert (a j) (insert (d j) W)
    have hR : R ∈ specialRights B A D j (f j) (a j) (d j) :=
      mem_image.mpr ⟨W,hw,rfl⟩
    refine ⟨R,mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ j,hR⟩),?_⟩
    exact insert_subset_iff.mpr ⟨mem_insert_self _ _,insert_subset_iff.mpr
      ⟨mem_insert_of_mem (mem_insert_self _ _),fun z hz =>
        mem_insert_of_mem (mem_insert_of_mem (restrictSelection_subset C V φ hz))⟩⟩

theorem canonical_cover_size (B : ι → Finset α) (A D R : Finset α)
    (a d : ι → α) (f : ι → ι)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (as : ∀ j, B j ∩ A = {a j}) (ds : ∀ j, B j ∩ D = {d j})
    (hf : ∀ j, f j ≠ j) (hn : 2 ≤ Fintype.card ι)
    (hR : R ∈ canonicalRights B A D a d f) : R.card = Fintype.card ι := by
  classical
  rcases mem_union.mp hR with h | h
  · exact card_choiceSet B bd R (mem_filter.mp h).1
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    have ha : a j ∈ B j ∩ A := by simp [as j]
    have hd : d j ∈ B j ∩ D := by simp [ds j]
    exact pair_rights_size B A D R j (f j) (a j) (d j) bd (mem_inter.mp ha).2
      (mem_inter.mp hd).2 hAD (hf j) hn hj

/-- The canonical lower bound and an explicit fixed-direction upper
    bound. The resulting equality is the disjoint-centre case of the
    known canonical construction. -/
theorem canonical_optimal (B : ι → Finset α) (A D : Finset α)
    (a d : ι → α) (f : ι → ι) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (as : ∀ j, B j ∩ A = {a j}) (ds : ∀ j, B j ∩ D = {d j})
    (ea : exteriorPalette B A = ∅) (ed : exteriorPalette B D = ∅)
    (hf : ∀ j, f j ≠ j) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card = m+2)
    (aS : ∀ j, (B j \ A).card = m+1) (dS : ∀ j, (B j \ D).card = m+1)
    (rS : ∀ j, (neutralBlocks B A D j).card = m) :
    let S := canonicalRights B A D a d f
    ((S.card:ℝ) = XILONAI.SpecialProfiles.U m) ∧
    (∀ R ∈ S, R.card = Fintype.card ι) ∧
    (∀ T, MinHit (Lists B A D) T → ∃ R ∈ S, R ⊆ T) := by
  classical
  dsimp only
  let S := canonicalRights B A D a d f
  have size : ∀ R ∈ S, R.card = Fintype.card ι :=
    fun R hr => canonical_cover_size B A D R a d f bd hAD as ds hf (by omega) hr
  have hit : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ S, R ⊆ T :=
    fun T ht => canonical_cover_witness B A D T a d f bd hAD as ds ea ed ht
  have FR : ((bothChoices B A D).card:ℝ) =
      ((m:ℝ)+2)^(m+2) - 2*((m:ℝ)+1)^(m+2) + (m:ℝ)^(m+2) := by
    have hc := count_bothChoices B A D bd
    change _ = _ + ∏ j,(neutralBlocks B A D j).card at hc
    simp only [bs,aS,dS,rS,prod_const,card_univ,hn] at hc
    have hr := congrArg (fun n : ℕ => (n:ℝ)) hc
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow] at hr
    linarith
  have db (j : ι) : (doubledAt B A D j).card = m^(m+1) := by
    rw [doubledAt_card B A D j bd hAD,as j,ds j,card_singleton,card_singleton,one_mul,one_mul]
    have hp [Fintype {k : ι // k≠j}] : (∏ k : {k : ι // k≠j},(neutralBlocks B A D k.1).card) = m^(m+1) := by
      simp only [rS,prod_const,card_univ,card_except j,hn]
      congr 1
    exact @hp (@Subtype.fintype ι (fun k => k ≠ j)
      (fun k => @instDecidableNot (k=j) (Classical.propDecidable (k=j))) _)
  have bdCount : (allDoubled B A D).card = (m+2)*m^(m+1) := by
    unfold allDoubled
    rw [card_biUnion (fun j _ k _ h => doubledAt_disjoint B A D bd hAD h)]
    simp [db,hn]
  have hmass : (∑ T ∈ targetUniverse B A D,
      uniformWeight B A D ((m:ℝ)+2) (m:ℝ) (((m:ℝ))^2) T) = XILONAI.SpecialProfiles.U m := by
    have hA : oneATargets B A D = ∅ := by simp [oneATargets,ea]
    have hD : oneATargets B D A = ∅ := by simp [oneATargets,ed]
    have h2 : twoExternal B A D = ∅ := by simp [twoExternal,pairImages,ea]
    rw [uniform_total_counts B A D _ _ _ bd hAD,FR,hA,hD,h2,bdCount]
    simp only [card_empty,Nat.cast_zero,zero_add,zero_div,add_zero,Nat.cast_mul,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow]
    simpa using XILONAI.SpecialProfiles.canonical_mass m (by omega)
  have lower : XILONAI.SpecialProfiles.U m ≤ (S.card:ℝ) := by
    have lower := uniform_cover_lower B A D m (m^2) bd hAD (by omega) (by omega)
      (by rw [hn]; have h : m ≤ m*m := by
            simpa using Nat.mul_le_mul_right m (show 1≤m by omega)
          simpa [pow_two] using h)
      (fun j => (bs j).trans hn.symm |>.le) (fun j => (rS j).le)
      (fun j k _ => by rw [rS j,rS k,pow_two])
      (fun j => by rw [rS j,hn,show m+2-2=m by omega,pow_two])
      (fun j => by simp [as j]) (fun j => by simp [ds j])
      (Or.inl ⟨ea,ed⟩) S size hit
    rw [hn,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,hmass] at lower
    exact lower
  have upperParts (j : ι) : (specialRights B A D j (f j) (a j) (d j)).card ≤ m^m := by
    let C : Free j (f j) → Finset α := fun k => neutralBlocks B A D k.1.1
    have cd : Pairwise fun k l => Disjoint (C k) (C l) :=
      fun k l h => neutral_disj B A D bd (fun e => h (Subtype.ext (Subtype.ext e)))
    have hh : (specialRights B A D j (f j) (a j) (d j)).card ≤ (choiceSets C).card := card_image_le
    have hc (k : Free j (f j)) : (C k).card = m := rS k.1.1
    rw [card_choiceSets C cd] at hh
    simpa only [hc,prod_const,card_univ,card_free j (f j) (hf j),hn,
      show m+2-1-1=m by omega] using hh
  have upper : (S.card:ℝ) ≤ XILONAI.SpecialProfiles.U m := by
    have hh : S.card ≤ (bothChoices B A D).card + Fintype.card ι * m^m := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left _ _
      simpa only [card_univ] using
        (card_biUnion_le_card_mul Finset.univ (fun j => specialRights B A D j (f j) (a j) (d j))
          (m^m) (fun j _ => upperParts j))
    have hr' : (S.card:ℝ) ≤ ((bothChoices B A D).card:ℝ) + (Fintype.card ι:ℝ)*(m:ℝ)^m := by
      exact_mod_cast hh
    rw [FR,hn] at hr'
    simpa [XILONAI.SpecialProfiles.U] using hr'
  exact ⟨le_antisymm upper lower,size,hit⟩

theorem exists_omit_direction (h : 2 ≤ Fintype.card ι) :
    ∃ f : ι → ι, ∀ j, f j ≠ j := by
  classical
  have hh : 1 < (Finset.univ : Finset ι).card := by rw [card_univ]; omega
  obtain ⟨x,_,y,_,hne⟩ := one_lt_card.mp hh
  refine ⟨fun k => if k=x then y else x,?_⟩
  intro k
  by_cases hk : k=x
  · simp [hk,hne.symm]
  · simp [hk,Ne.symm hk]

#print axioms canonical_cover_witness
#print axioms canonical_cover_size
#print axioms canonical_optimal
#print axioms exists_omit_direction
end XILONAI.Transversals
