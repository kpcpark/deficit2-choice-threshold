import MarkedCount

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

def withoutColor (B : ι → Finset α) (d0 : α) (i : ι) : Finset α := (B i).erase d0

noncomputable def pendentNormal (B : ι → Finset α) (A D : Finset α) (d0 : α) :
    Finset (Finset α) := by
  classical
  exact (oneATargets B A D).filter (fun T => d0 ∉ T)

noncomputable def pendentZero (B : ι → Finset α) (A D : Finset α) (d0 : α) :
    Finset (Finset α) := by
  classical
  exact (oneATargets B A D).filter (fun T => d0 ∈ T ∧ ¬ Private T D d0)

@[simp] theorem mem_pendentNormal (B : ι → Finset α) (A D T : Finset α) (d0 : α) :
    T ∈ pendentNormal B A D d0 ↔ T ∈ oneATargets B A D ∧ d0 ∉ T := by
  classical
  simp [pendentNormal]

@[simp] theorem mem_pendentZero (B : ι → Finset α) (A D T : Finset α) (d0 : α) :
    T ∈ pendentZero B A D d0 ↔
      T ∈ oneATargets B A D ∧ d0 ∈ T ∧ ¬ Private T D d0 := by
  classical
  simp [pendentZero]

omit [Fintype ι] in
theorem exteriorPalette_withoutColor (B : ι → Finset α) (A : Finset α) (d0 : α)
    (hd : d0 ∉ A) : exteriorPalette (withoutColor B d0) A = exteriorPalette B A := by
  ext x
  simp only [mem_exteriorPalette]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun j hxj => h j ?_⟩
    exact mem_erase.mpr ⟨fun e => hd (e ▸ hx),hxj⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun j hxj => h j (mem_erase.mp hxj).2⟩

theorem oneABases_withoutColor [DecidableEq ι] (B : ι → Finset α) (A D : Finset α)
    (d0 : α) (bd : Pairwise fun i j => Disjoint (B i) (B j)) :
    oneABases (withoutColor B d0) A D = (by
      classical exact (oneABases B A D).filter (fun T => d0 ∉ T)) := by
  classical
  let C := fun j => B j \ A
  have cd : Pairwise fun i j => Disjoint (C i) (C j) :=
    fun i j h => (bd h).mono sdiff_subset sdiff_subset
  have hC : (fun j => withoutColor B d0 j \ A) = (fun j => C j \ {d0}) := by
    funext j
    ext x
    simp [C,withoutColor]
    tauto
  unfold oneABases
  rw [hC,choiceSets_avoid C cd]
  ext T
  simp only [mem_filter]
  have hs : Disjoint T ({d0}:Finset α) ↔ d0 ∉ T := by simp
  rw [hs]
  tauto

theorem pendentNormal_eq [DecidableEq ι] (B : ι → Finset α) (A D : Finset α) (d0 : α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hd : d0 ∉ A) :
    pendentNormal B A D d0 = oneATargets (withoutColor B d0) A D := by
  classical
  unfold pendentNormal oneATargets
  rw [exteriorPalette_withoutColor B A d0 hd,oneABases_withoutColor B A D d0 bd]
  ext T
  simp only [mem_filter,mem_image,mem_product]
  constructor
  · rintro ⟨⟨⟨a,R⟩,⟨ha,hR⟩,rfl⟩,ht⟩
    exact ⟨(a,R),⟨ha,hR,fun h => ht (mem_insert_of_mem h)⟩,rfl⟩
  · rintro ⟨⟨a,R⟩,⟨ha,hR,hn⟩,rfl⟩
    refine ⟨⟨(a,R),⟨ha,hR⟩,rfl⟩,fun ht => ?_⟩
    rcases mem_insert.mp ht with h | h
    · exact hd (h.symm ▸ ((mem_exteriorPalette B A a).mp ha).1)
    · exact hn h

theorem pendentNormal_card [DecidableEq ι] (B : ι → Finset α) (A D : Finset α) (d0 : α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hd : d0 ∉ A) :
    (pendentNormal B A D d0).card +
      (exteriorPalette B A).card * (∏ i,(withoutColor B d0 i \ (A ∪ D)).card) =
      (exteriorPalette B A).card * (∏ i,(withoutColor B d0 i \ A).card) := by
  rw [pendentNormal_eq B A D d0 bd hd,←exteriorPalette_withoutColor B A d0 hd]
  exact count_oneATargets _ A D (fun i j h => (bd h).mono (erase_subset _ _) (erase_subset _ _))

theorem pendent_partition [DecidableEq ι] (B : ι → Finset α) (A D : Finset α)
    (i : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (he : exteriorPalette B A = {a}) :
    oneATargets B A D = pendentNormal B A D d0 ∪
      pendentSpecial B A D i a d0 ∪ pendentZero B A D d0 := by
  classical
  ext T
  simp only [mem_union,mem_pendentNormal,mem_pendentZero,
    mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA]
  constructor
  · intro hm
    by_cases hz : d0 ∈ T
    · by_cases hp : Private T D d0
      · obtain ⟨_,x,hxt,hxA,hxo,_⟩ := (mem_oneATargets_iff B A D T bd hAD).mp hm
        have hx : x ∈ exteriorPalette B A := (mem_exteriorPalette B A x).mpr ⟨hxA,hxo⟩
        rw [he,mem_singleton] at hx
        exact Or.inl (Or.inr ⟨hm,hx ▸ hxt,hz,hp⟩)
      · exact Or.inr ⟨hm,hz,hp⟩
    · exact Or.inl (Or.inl ⟨hm,hz⟩)
  · tauto

theorem pendent_partition_cards [DecidableEq ι] (B : ι → Finset α) (A D : Finset α)
    (i : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (he : exteriorPalette B A = {a}) :
    (oneATargets B A D).card = (pendentNormal B A D d0).card +
      (pendentSpecial B A D i a d0).card + (pendentZero B A D d0).card := by
  classical
  have find := fun T => mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA
  have h1 : Disjoint (pendentNormal B A D d0) (pendentSpecial B A D i a d0) :=
    disjoint_left.mpr fun T hn hs => ((mem_pendentNormal B A D T d0).mp hn).2 ((find T).mp hs).2.2.1
  have h2 : Disjoint (pendentNormal B A D d0 ∪ pendentSpecial B A D i a d0)
      (pendentZero B A D d0) := by
    apply disjoint_left.mpr
    intro T ht hz
    obtain ⟨_,hdt,hp⟩ := (mem_pendentZero B A D T d0).mp hz
    rcases mem_union.mp ht with hn | hs
    · exact ((mem_pendentNormal B A D T d0).mp hn).2 hdt
    · exact hp ((find T).mp hs).2.2.2
  rw [pendent_partition B A D i a d0 bd hAD hdi hdD hao haA he,
    card_union_of_disjoint h2,card_union_of_disjoint h1]

noncomputable def pendentExteriorWeight [DecidableEq ι] (B : ι → Finset α)
    (A D : Finset α) (i : ι) (a d0 : α) (wN wS : ℝ) (T : Finset α) : ℝ :=
  classWeight (pendentNormal B A D d0) wN T +
  classWeight (pendentSpecial B A D i a d0) wS T

theorem pendent_classWeight_zero [DecidableEq ι] (B : ι → Finset α)
    (A D T : Finset α) (i : ι) (a d0 : α) (wN wS : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hz : T ∈ pendentZero B A D d0) :
    pendentExteriorWeight B A D i a d0 wN wS T = 0 := by
  obtain ⟨_,hdt,hp⟩ := (mem_pendentZero B A D T d0).mp hz
  have hn : T ∉ pendentNormal B A D d0 :=
    fun h => ((mem_pendentNormal B A D T d0).mp h).2 hdt
  have hs : T ∉ pendentSpecial B A D i a d0 :=
    fun h => hp ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp h).2.2.2
  simp [pendentExteriorWeight,classWeight,hn,hs]

theorem sum_pendentExterior_formula [DecidableEq ι] (B : ι → Finset α) (A D : Finset α)
    (i : ι) (a d0 : α) (wN wS : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A) :
    (∑ T ∈ targetUniverse B A D, pendentExteriorWeight B A D i a d0 wN wS T) =
      ((exteriorPalette B A).card:ℝ) *
      ((∏ j,((withoutColor B d0 j \ A).card:ℝ)) -
        (∏ j,((withoutColor B d0 j \ (A ∪ D)).card:ℝ))) * wN +
      (∏ j ∈ (Finset.univ : Finset ι).erase i, ((neutralBlocks B A D j).card:ℝ)) * wS := by
  classical
  have subN : pendentNormal B A D d0 ⊆ targetUniverse B A D := by
    intro T ht
    have hh := ((mem_pendentNormal B A D T d0).mp ht).1
    simp [targetUniverse,hh]
  have subS : pendentSpecial B A D i a d0 ⊆ targetUniverse B A D := by
    intro T ht
    have hh := ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp ht).1
    simp [targetUniverse,hh]
  have hd : d0 ∉ A := fun h => disjoint_left.mp hAD h hdD
  have hN := congrArg (fun n : ℕ => (n:ℝ)) (pendentNormal_card B A D d0 bd hd)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_prod] at hN
  have hn' : ((pendentNormal B A D d0).card:ℝ) =
      ((exteriorPalette B A).card:ℝ) *
      ((∏ j,((withoutColor B d0 j \ A).card:ℝ)) -
        (∏ j,((withoutColor B d0 j \ (A ∪ D)).card:ℝ))) := by linarith
  have hS := congrArg (fun n : ℕ => (n:ℝ)) (pendentSpecial_card B A D i a d0 bd hdi hao)
  simp only [Nat.cast_prod] at hS
  unfold pendentExteriorWeight
  rw [sum_add_distrib,sum_classWeight _ _ subN,sum_classWeight _ _ subS,hn',hS]

theorem prod_one_pivot [DecidableEq ι] (f : ι → ℕ) (i : ι) (c : ℕ)
    (h : ∀ j, j ≠ i → f j = c) :
    (∏ j, f j) = f i * c^(Fintype.card ι - 1) := by
  rw [← mul_prod_erase Finset.univ f (mem_univ i)]
  congr 1
  calc
    _ = ∏ _j ∈ (Finset.univ : Finset ι).erase i, c :=
      prod_congr rfl fun j hj => h j (mem_erase.mp hj).1
    _ = _ := by simp

/-- All three E₁ slice counts expressed in terms of block sizes.
    The equalities use addition rather than truncated Nat subtraction. -/
theorem pendent_three_counts [DecidableEq ι] (B : ι → Finset α)
    (A D : Finset α) (i : ι) (a d0 : α) (p q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (he : exteriorPalette B A = {a})
    (hAi : (B i \ A).card = p+1)
    (hA : ∀ j, j ≠ i → (B j \ A).card = p)
    (hNi : (neutralBlocks B A D i).card = p)
    (hN : ∀ j, j ≠ i → (neutralBlocks B A D j).card = q)
    (hShort : ∀ j, (withoutColor B d0 j \ A).card = p) :
    let k := Fintype.card ι - 1
    (pendentNormal B A D d0).card + p*q^k = p*p^k ∧
    (pendentSpecial B A D i a d0).card = q^k ∧
    (pendentZero B A D d0).card + q^k = p^k := by
  dsimp only
  let k := Fintype.card ι - 1
  have P_A := prod_one_pivot (fun j => (B j \ A).card) i p hA
  rw [hAi] at P_A
  have P_N := prod_one_pivot (fun j => (neutralBlocks B A D j).card) i q hN
  rw [hNi] at P_N
  have hshortN (j : ι) : withoutColor B d0 j \ (A ∪ D) = neutralBlocks B A D j := by
    ext z
    constructor
    · intro hz
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨(mem_erase.mp hb).2,hn⟩
    · intro hz
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hz
      have hzd : z ≠ d0 := fun h => hn (mem_union_right A (h.symm ▸ hdD))
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzd,hb⟩,hn⟩
  have kstep : k+1 = Fintype.card ι := by
    have hh := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
    omega
  have P_short : (∏ j,(withoutColor B d0 j \ A).card) = p*p^k := by
    simp only [hShort,prod_const,card_univ]
    rw [← kstep,pow_succ,Nat.mul_comm]
  have h_normal := pendentNormal_card B A D d0 bd (fun h => disjoint_left.mp hAD h hdD)
  simp only [he,card_singleton,one_mul,hshortN] at h_normal
  rw [P_N,P_short] at h_normal
  have h_special := pendentSpecial_card B A D i a d0 bd hdi hao
  rw [show (∏ j ∈ (Finset.univ : Finset ι).erase i, (neutralBlocks B A D j).card) =
      (∏ _j ∈ (Finset.univ : Finset ι).erase i, q) from
        prod_congr rfl (fun j hj => hN j (mem_erase.mp hj).1)] at h_special
  simp at h_special
  have h_total := count_oneATargets B A D bd
  change _ + _ * (∏ j,(neutralBlocks B A D j).card) = _ at h_total
  simp only [he,card_singleton,one_mul] at h_total
  rw [P_N,P_A] at h_total
  have ht' : (oneATargets B A D).card + p*q^k = p*p^k+p^k := by
    simpa only [Nat.add_mul,one_mul] using h_total
  have h_part := pendent_partition_cards B A D i a d0 bd hAD hdi hdD hao haA he
  have hnK : (pendentNormal B A D d0).card + p*q^k = p*p^k := h_normal
  have hsK : (pendentSpecial B A D i a d0).card = q^k := h_special
  refine ⟨h_normal,h_special,?_⟩
  change (pendentZero B A D d0).card + q^k = p^k
  apply Nat.add_right_cancel (m := p*p^k)
  calc
    _ = (pendentZero B A D d0).card + (pendentSpecial B A D i a d0).card +
      ((pendentNormal B A D d0).card + p*q^k) := by rw [hsK,hnK]
    _ = (oneATargets B A D).card + p*q^k := by rw [h_part]; ac_rfl
    _ = p*p^k+p^k := ht'
    _ = _ := Nat.add_comm _ _

noncomputable def pendentWeight [DecidableEq ι] (B : ι → Finset α)
    (A D : Finset α) (i : ι) (a d0 : α) (p q : ℝ) (T : Finset α) : ℝ :=
  ordinaryWeight B A D 1 0 0 0 (fun _ => 1/p) T +
    pendentExteriorWeight B A D i a d0 (1/p) (1/q) T

/-- Assembly of the entire E₁ mass from the four nonzero class counts. -/
theorem pendent_total_of_classes [DecidableEq ι] (B : ι → Finset α) (A D : Finset α)
    (i : ι) (a d0 : α) (m : ℕ) (hm : 0 < m)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hF : ((bothChoices B A D).card:ℝ) =
      ((m:ℝ)+2)^(m+2) - ((m:ℝ)+2)*((m:ℝ)+1)^(m+1) -
      ((m:ℝ)+1)^(m+2) + ((m:ℝ)+1)*(m:ℝ)^(m+1))
    (hD : ((allDoubled B A D).card:ℝ) = ((m:ℝ)+1)^2 * (m:ℝ)^m)
    (hN : ((pendentNormal B A D d0).card:ℝ) =
      ((m:ℝ)+1)*(((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)))
    (hS : ((pendentSpecial B A D i a d0).card:ℝ) = (m:ℝ)^(m+1)) :
    (∑ T ∈ targetUniverse B A D, pendentWeight B A D i a d0 ((m:ℝ)+1) m T) =
      XILONAI.SpecialProfiles.U m := by
  classical
  have subN : pendentNormal B A D d0 ⊆ targetUniverse B A D := by
    intro T ht
    have hh := ((mem_pendentNormal B A D T d0).mp ht).1
    simp [targetUniverse,hh]
  have subS : pendentSpecial B A D i a d0 ⊆ targetUniverse B A D := by
    intro T ht
    have hh := ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp ht).1
    simp [targetUniverse,hh]
  have hdCount : (allDoubled B A D).card = ∑ j,(doubledAt B A D j).card := by
    unfold allDoubled
    exact card_biUnion (fun j _ k _ h => doubledAt_disjoint B A D bd hAD h)
  have hdMass : (∑ j, ((doubledAt B A D j).card:ℝ)*(1/((m:ℝ)+1))) =
      ((allDoubled B A D).card:ℝ)/((m:ℝ)+1) := by
    rw [← sum_mul,hdCount,Nat.cast_sum]
    ring
  unfold pendentWeight pendentExteriorWeight
  rw [sum_add_distrib,sum_ordinaryWeight,sum_add_distrib,
    sum_classWeight _ _ subN,sum_classWeight _ _ subS,hF,hN,hS]
  simp only [mul_zero,mul_one,add_zero]
  rw [hdMass,hD,← XILONAI.SpecialProfiles.pendent_mass m hm]
  ring

#print axioms pendentNormal_card
#print axioms pendent_partition_cards
#print axioms pendent_classWeight_zero
#print axioms sum_pendentExterior_formula
#print axioms pendent_three_counts
#print axioms pendent_total_of_classes
end XILONAI.Transversals
