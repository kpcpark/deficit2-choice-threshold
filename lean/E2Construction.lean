import E1Construction

namespace XILONAI.Transversals
open Finset
set_option maxHeartbeats 1200000
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

noncomputable def e2RightFamily (B : ι → Finset α) (A D : Finset α)
    (i f : ι) (a d : α) : Finset (Finset α) :=
  bothChoices B A D ∪ normalZeroRights B A D i a ∪ normalZeroRights B D A i d ∪
    specialRights B A D i f a d ∪ doubleRights B A D i

theorem cover_one_E2 (B : ι → Finset α) (A D T : Finset α) (i : ι) (a : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (haA : a ∈ A) (eA : exteriorPalette B A = {a}) (noDi : Disjoint (B i) D)
    (hT : T ∈ oneATargets B A D) :
    ∃ R ∈ normalZeroRights B A D i a, R ⊆ T := by
  obtain ⟨hm,_,_,_,_,_⟩ := (mem_oneATargets_iff B A D T bd hAD).mp hT
  obtain ⟨d,hdt,hd⟩ := hm.1 (.inr true)
  exact cover_normalZero B A D T i a a bd hAD eA
    (fun z hz hzd => False.elim (disjoint_left.mp noDi hz hzd)) hT
    ⟨d,hdt,hd,fun h => disjoint_left.mp hAD haA (h ▸ hd)⟩

theorem cover_two_E2 (B : ι → Finset α) (A D T : Finset α) (i f : ι) (a d : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k))
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (hT : T ∈ twoExternal B A D) :
    ∃ R ∈ specialRights B A D i f a d, R ⊆ T := by
  classical
  obtain ⟨a',ha,d',hd,V,hV,rfl⟩ := (mem_pairImages _ _ _ _).mp hT
  have ha' : a'=a := by simpa [eA] using ha
  have hd' : d'=d := by simpa [eD] using hd
  subst a'
  subst d'
  let C := neutralBlocks B A D
  let φ (j : Free i f) := j.1.1
  let W := restrictSelection C V φ
  have hw := restrictSelection_choices C V φ
    (fun x y h => Subtype.ext (Subtype.ext h)) (neutral_disj B A D bd) hV
  refine ⟨insert a (insert d W),mem_image.mpr ⟨W,hw,rfl⟩,?_⟩
  exact insert_subset_iff.mpr ⟨mem_insert_self _ _,insert_subset_iff.mpr
    ⟨mem_insert_of_mem (mem_insert_self _ _),fun z hz =>
      mem_insert_of_mem (mem_insert_of_mem (restrictSelection_subset C V φ hz))⟩⟩

theorem e2RightFamily_covers (B : ι → Finset α) (A D T : Finset α)
    (i f : ι) (a d : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (haA : a ∈ A) (hdD : d ∈ D)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (noAi : Disjoint (B i) A) (noDi : Disjoint (B i) D)
    (hm : MinHit (Lists B A D) T) :
    ∃ R ∈ e2RightFamily B A D i f a d, R ⊆ T := by
  classical
  rcases minimal_count_classes B A D T bd hAD hm with h | h | h | h | h
  · exact ⟨T,by simp [e2RightFamily,h],Subset.rfl⟩
  · obtain ⟨R,hR,inc⟩ := cover_one_E2 B A D T i a bd hAD haA eA noDi h
    exact ⟨R,by simp [e2RightFamily,hR],inc⟩
  · obtain ⟨R,hR,inc⟩ := cover_one_E2 B D A T i d bd hAD.symm hdD eD noAi h
    exact ⟨R,by simp [e2RightFamily,hR],inc⟩
  · obtain ⟨R,hR,inc⟩ := cover_two_E2 B A D T i f a d bd eA eD h
    exact ⟨R,by simp [e2RightFamily,hR],inc⟩
  · obtain ⟨R,hR,inc⟩ := cover_double_construct B A D T i bd hAD noAi h
    exact ⟨R,by simp [e2RightFamily,hR],inc⟩

theorem normal_rights_size (B : ι → Finset α) (A D R : Finset α)
    (i : ι) (a : α) (bd : Pairwise fun j k => Disjoint (B j) (B k))
    (haA : a ∈ A) (hR : R ∈ normalZeroRights B A D i a) :
    R.card = Fintype.card ι := by
  classical
  change R ∈ (oneABases (fun j : Active i => B j.1) A D).image (insert a) at hR
  obtain ⟨T,hbase,he⟩ := mem_image.mp hR
  subst R
  unfold oneABases at hbase
  let C : Active i → Finset α := fun j => B j.1 \ A
  have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => (bd (fun e => h (Subtype.ext e))).mono sdiff_subset sdiff_subset
  have hT : T ∈ choiceSets C := (mem_filter.mp hbase).1
  have ha : a ∉ T := by
    intro h
    obtain ⟨j,hj⟩ := ((mem_choiceSets_iff C cd T).mp hT).2 a h
    exact (mem_sdiff.mp hj).2 haA
  change (insert a T).card = _
  rw [card_insert_of_notMem ha,card_choiceSet C cd T hT,card_except i]
  have hpos := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  omega

theorem pair_rights_size (B : ι → Finset α) (A D R : Finset α)
    (i f : ι) (a d : α) (bd : Pairwise fun j k => Disjoint (B j) (B k))
    (haA : a ∈ A) (hdD : d ∈ D) (hAD : Disjoint A D)
    (hfi : f ≠ i) (hn : 2 ≤ Fintype.card ι) (hR : R ∈ specialRights B A D i f a d) :
    R.card = Fintype.card ι := by
  classical
  let C : Free i f → Finset α := fun j => neutralBlocks B A D j.1.1
  change R ∈ (choiceSets C).image (fun X => insert a (insert d X)) at hR
  obtain ⟨T,hT,he⟩ := mem_image.mp hR
  subst R
  have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => neutral_disj B A D bd (fun e => h (Subtype.ext (Subtype.ext e)))
  have inside := ((mem_choiceSets_iff C cd T).mp hT).2
  have ha : a ∉ T := by
    intro hz
    obtain ⟨j,hj⟩ := inside a hz
    exact (mem_sdiff.mp hj).2 (mem_union_left D haA)
  have hd : d ∉ T := by
    intro hz
    obtain ⟨j,hj⟩ := inside d hz
    exact (mem_sdiff.mp hj).2 (mem_union_right A hdD)
  have had : a ≠ d := fun h => disjoint_left.mp hAD haA (h.symm ▸ hdD)
  have hax : a ∉ insert d T := by simp [had,ha]
  change (insert a (insert d T)).card = _
  rw [card_insert_of_notMem hax,card_insert_of_notMem hd,card_choiceSet C cd T hT,
    card_free i f hfi]
  omega

theorem e2RightFamily_size (B : ι → Finset α) (A D R : Finset α)
    (i f : ι) (a d : α) (bd : Pairwise fun j k => Disjoint (B j) (B k))
    (haA : a ∈ A) (hdD : d ∈ D) (hAD : Disjoint A D)
    (hfi : f ≠ i) (hn : 2 ≤ Fintype.card ι) (hR : R ∈ e2RightFamily B A D i f a d) :
    R.card = Fintype.card ι := by
  classical
  simp only [e2RightFamily,mem_union] at hR
  rcases hR with (((h | h) | h) | h) | h
  · exact card_choiceSet B bd R (mem_filter.mp h).1
  · exact normal_rights_size B A D R i a bd haA h
  · exact normal_rights_size B D A R i d bd hdD h
  · exact pair_rights_size B A D R i f a d bd haA hdD hAD hfi hn h
  · have bd' : Pairwise fun j k : Active i => Disjoint (B j.1) (B k.1) :=
      fun j k hz => bd (fun e => hz (Subtype.ext e))
    have hh : R ∈ allDoubled (fun j : Active i => B j.1) A D := h
    obtain ⟨hm,hd⟩ := (mem_allDoubled_iff _ A D R bd' hAD).mp hh
    have hc := double_card _ A D R bd' (fun j => hm.1 (.inl j)) hd
    rw [card_except i] at hc
    omega

theorem e2RightFamily_card_le (B : ι → Finset α) (A D : Finset α)
    (i f : ι) (a d : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hfi : f ≠ i) (hn : Fintype.card ι = m+2)
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2) (d0 : (B i \ D).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, j ≠ i → (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+2)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1) :
    ((e2RightFamily B A D i f a d).card:ℝ) ≤ XILONAI.SpecialProfiles.U m := by
  classical
  have act : Fintype.card (Active i) = m+1 := by rw [card_except i,hn]; omega
  have free : Fintype.card (Free i f) = m := by rw [card_free i f hfi,hn]; omega
  let C (j : Active i) := B j.1
  have cd : Pairwise fun j k => Disjoint (C j) (C k) :=
    fun j k h => bd (fun e => h (Subtype.ext e))
  have normalBound (X Y : Finset α) (z : α)
      (hx : ∀ j : Active i, (C j \ X).card = m+1)
      (hy : ∀ j : Active i, (C j \ (X ∪ Y)).card = m) :
      ((normalZeroRights B X Y i z).card:ℝ) ≤ ((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1) := by
    have hN0 := count_oneABases C X Y cd
    have hN1 : (normalZeroRights B X Y i z).card ≤ (oneABases C X Y).card := card_image_le
    simp only [hx,hy,prod_const,card_univ,act] at hN0
    have hNR := congrArg (fun n : ℕ => (n:ℝ)) hN0
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hNR
    have hh : ((normalZeroRights B X Y i z).card:ℝ) ≤ (oneABases C X Y).card := by exact_mod_cast hN1
    linarith
  have hNA := normalBound A D a (fun j => aS j.1 j.2) (fun j => rS j.1 j.2)
  have hND := normalBound D A d (fun j => dS j.1 j.2) (fun j => by
    rw [union_comm D A]
    exact rS j.1 j.2)
  let G (j : Free i f) := neutralBlocks B A D j.1.1
  have gd : Pairwise fun j k => Disjoint (G j) (G k) :=
    fun j k h => neutral_disj B A D bd (fun e => h (Subtype.ext (Subtype.ext e)))
  have hb (j : Free i f) : (G j).card = m := rS j.1.1 j.1.2
  have hS0 : (specialRights B A D i f a d).card ≤ m^m := by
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
  have hF : ((bothChoices B A D).card:ℝ) =
      ((m:ℝ)+2)^(m+2) - 2*((m:ℝ)+2)*((m:ℝ)+1)^(m+1) + ((m:ℝ)+2)*(m:ℝ)^(m+1) := by
    have hA := prod_one_pivot (fun j => (B j \ A).card) i (m+1) aS
    have hD := prod_one_pivot (fun j => (B j \ D).card) i (m+1) dS
    have hN := prod_one_pivot (fun j => (neutralBlocks B A D j).card) i m rS
    rw [a0,hn] at hA
    rw [d0,hn] at hD
    rw [r0,hn] at hN
    have hc := count_bothChoices B A D bd
    change _ = _ + ∏ j,(neutralBlocks B A D j).card at hc
    rw [hA,hD,hN] at hc
    simp only [bs,prod_const,card_univ,hn] at hc
    have hr := congrArg (fun n : ℕ => (n:ℝ)) hc
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hr
    rw [show m+2-1=m+1 by omega] at hr
    linarith
  have hS : ((specialRights B A D i f a d).card:ℝ) ≤ (m:ℝ)^m := by exact_mod_cast hS0
  have hD : ((doubleRights B A D i).card:ℝ) = ((m:ℝ)+1)*(m:ℝ)^m := by exact_mod_cast hD0
  have hsum : (e2RightFamily B A D i f a d).card ≤
      (bothChoices B A D).card + (normalZeroRights B A D i a).card +
      (normalZeroRights B D A i d).card +
      (specialRights B A D i f a d).card + (doubleRights B A D i).card := by
    unfold e2RightFamily
    exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)
  have hsumR : ((e2RightFamily B A D i f a d).card:ℝ) ≤
      ((bothChoices B A D).card:ℝ) + ((normalZeroRights B A D i a).card:ℝ) +
      ((normalZeroRights B D A i d).card:ℝ) +
      ((specialRights B A D i f a d).card:ℝ) + ((doubleRights B A D i).card:ℝ) := by
    exact_mod_cast hsum
  rw [hF,hD] at hsumR
  calc
    _ ≤ _ := hsumR
    _ ≤ (((m:ℝ)+2)^(m+2) - 2*((m:ℝ)+2)*((m:ℝ)+1)^(m+1) +
      ((m:ℝ)+2)*(m:ℝ)^(m+1)) + (((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)) +
      (((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)) +
      (m:ℝ)^m + ((m:ℝ)+1)*(m:ℝ)^m := by linarith only [hNA,hND,hS]
    _ = _ := by
      unfold XILONAI.SpecialProfiles.U
      simp only [pow_add,pow_one]
      ring

theorem e2Doubled_count (B : ι → Finset α) (A D : Finset α)
    (i : ι) (m : ℕ) (bd : Pairwise fun j k => Disjoint (B j) (B k))
    (hAD : Disjoint A D) (hn : Fintype.card ι = m+2)
    (r0 : (neutralBlocks B A D i).card = m+2)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (z0 : (B i ∩ A).card = 0)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1) :
    (allDoubled B A D).card = (m+2)*(m+1)*m^m := by
  classical
  have hterm (j : ι) (hj : j ≠ i) : (doubledAt B A D j).card = (m+2)*m^m := by
    rw [doubledAt_card B A D j bd hAD,aMark j hj,dMark j hj,one_mul,one_mul]
    have hsub [Fintype {k : ι // k ≠ j}] :
        (∏ k : {k : ι // k ≠ j},(neutralBlocks B A D k.1).card) =
        ∏ k ∈ (Finset.univ : Finset ι).erase j,(neutralBlocks B A D k).card :=
      (Finset.prod_subtype (p := fun k : ι => k ≠ j) (Finset.univ.erase j) (by simp)
        (fun k => (neutralBlocks B A D k).card)).symm
    refine Eq.trans (@hsub (@Subtype.fintype ι (fun k => k ≠ j)
      (fun k => @instDecidableNot (k = j) (Classical.propDecidable (k = j))) _)) ?_
    have hi : i ∈ (Finset.univ : Finset ι).erase j := mem_erase.mpr ⟨hj.symm,mem_univ i⟩
    rw [← mul_prod_erase _ _ hi,r0]
    congr 1
    calc
      _ = ∏ _k ∈ ((Finset.univ : Finset ι).erase j).erase i, m :=
        prod_congr rfl fun k hk => rS k (mem_erase.mp hk).1
      _ = _ := by
        rw [prod_const,card_erase_of_mem hi,card_erase_of_mem (mem_univ j),card_univ,hn]
        simp
  have htotal : (allDoubled B A D).card = (m+2)*(m+1)*m^m := by
    unfold allDoubled
    rw [card_biUnion (fun j _ k _ h => doubledAt_disjoint B A D bd hAD h)]
    rw [← add_sum_erase Finset.univ (fun j => (doubledAt B A D j).card) (mem_univ i)]
    have hzero : (doubledAt B A D i).card = 0 := by
      rw [doubledAt_card B A D i bd hAD,z0,zero_mul,zero_mul]
    rw [hzero,zero_add]
    rw [show (∑ j ∈ (Finset.univ : Finset ι).erase i,(doubledAt B A D j).card) =
        ∑ _j ∈ (Finset.univ : Finset ι).erase i,(m+2)*m^m from
          sum_congr rfl (fun j hj => hterm j (mem_erase.mp hj).1)]
    simp [card_erase_of_mem (mem_univ i),hn,Nat.mul_comm,Nat.mul_left_comm]
  exact htotal

/-- The concrete E₂ candidate dual has mass U₂(s). Feasibility
    of this weight on every right list is a separate assertion. -/
theorem e2_ordinaryMass (B : ι → Finset α) (A D : Finset α)
    (i : ι) (a d : α) (m : ℕ) (hm : 0 < m)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hn : Fintype.card ι = m+2)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2) (d0 : (B i \ D).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, j ≠ i → (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+2)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (z0 : (B i ∩ A).card = 0)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1) :
    let s : ℝ := m+2
    let q : ℝ := m
    (∑ T ∈ targetUniverse B A D,
      ordinaryWeight B A D 1 (1/s) (1/s) (1/(s*q)) (fun _ => 1/s) T) =
      XILONAI.SpecialProfiles.U m := by
  classical
  dsimp only
  have P_A := prod_one_pivot (fun j => (B j \ A).card) i (m+1) aS
  have P_D := prod_one_pivot (fun j => (B j \ D).card) i (m+1) dS
  have P_0 := prod_one_pivot (fun j => (neutralBlocks B A D j).card) i m rS
  rw [a0,hn,show m+2-1=m+1 by omega] at P_A
  rw [d0,hn,show m+2-1=m+1 by omega] at P_D
  rw [r0,hn,show m+2-1=m+1 by omega] at P_0
  have hF := count_bothChoices B A D bd
  change _ = _ + ∏ j,(neutralBlocks B A D j).card at hF
  rw [P_A,P_D,P_0] at hF
  simp only [bs,prod_const,card_univ,hn] at hF
  have hFR := congrArg (fun n : ℕ => (n:ℝ)) hF
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hFR
  have h1A := count_oneATargets B A D bd
  change _ + _ * (∏ j,(neutralBlocks B A D j).card) = _ at h1A
  simp only [eA,card_singleton,one_mul,P_A,P_0] at h1A
  have h1D := count_oneATargets B D A bd
  rw [union_comm D A] at h1D
  change _ + _ * (∏ j,(neutralBlocks B A D j).card) = _ at h1D
  simp only [eD,card_singleton,one_mul,P_D,P_0] at h1D
  have h1AR := congrArg (fun n : ℕ => (n:ℝ)) h1A
  have h1DR := congrArg (fun n : ℕ => (n:ℝ)) h1D
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h1AR h1DR
  have h2 := twoExternal_card B A D bd hAD
  simp only [eA,eD,card_singleton,one_mul,P_0] at h2
  have h2R : ((twoExternal B A D).card:ℝ) = ((m:ℝ)+2)*(m:ℝ)^(m+1) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ℝ)) h2
  have hdb := e2Doubled_count B A D i m bd hAD hn r0 rS z0 aMark dMark
  have hdbR : ((allDoubled B A D).card:ℝ) = ((m:ℝ)+2)*((m:ℝ)+1)*(m:ℝ)^m := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      congrArg (fun n : ℕ => (n:ℝ)) hdb
  have hdbSum : (allDoubled B A D).card = ∑ j,(doubledAt B A D j).card := by
    unfold allDoubled
    exact card_biUnion (fun j _ k _ h => doubledAt_disjoint B A D bd hAD h)
  rw [sum_ordinaryWeight,← sum_mul,← Nat.cast_sum,← hdbSum,hdbR,h2R]
  rw [← XILONAI.SpecialProfiles.isolated_mass m hm]
  simp only [mul_one]
  rw [show ((bothChoices B A D).card:ℝ) =
    ((m:ℝ)+2)^(m+2) - 2*((m:ℝ)+2)*((m:ℝ)+1)^(m+1) + ((m:ℝ)+2)*(m:ℝ)^(m+1) by linarith]
  rw [show ((oneATargets B A D).card:ℝ) = ((m:ℝ)+2)*(((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)) by linarith]
  rw [show ((oneATargets B D A).card:ℝ) = ((m:ℝ)+2)*(((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)) by linarith]
  simp only [pow_add,pow_one]
  ring

#print axioms e2RightFamily_covers
#print axioms e2RightFamily_size
#print axioms e2RightFamily_card_le
#print axioms e2Doubled_count
#print axioms e2_ordinaryMass
end XILONAI.Transversals
