import PendentCapacity

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem pendentExteriorWeight_inside_zero
    (B : ι → Finset α) (A D T : Finset α) (i : ι) (a d0 : α) (p q : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hin : ∀ z ∈ T, ¬ Outside B z) :
    pendentExteriorWeight B A D i a d0 p q T = 0 := by
  have hn : T ∉ oneATargets B A D := by
    intro ht
    obtain ⟨_,x,hx,_,ho,_⟩ := (mem_oneATargets_iff B A D T bd hAD).mp ht
    exact hin x hx ho
  have hN : T ∉ pendentNormal B A D d0 := fun h =>
    hn ((mem_pendentNormal B A D T d0).mp h).1
  have hS : T ∉ pendentSpecial B A D i a d0 := fun h =>
    hn ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp h).1
  simp [pendentExteriorWeight,classWeight,hN,hS]

theorem pendentWeight_double
    (B : ι → Finset α) (A D T : Finset α) (i : ι) (a d0 : α) (p q : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hm : MinHit (Lists B A D) T) (hd : Double B A D T) :
    pendentWeight B A D i a d0 p q T = 1/p := by
  classical
  have h0 : T ∉ bothChoices B A D := by
    intro ht
    have hc := ((mem_bothChoices_iff B A D T bd).mp ht).2
    have hc' := double_card B A D T bd (fun j => hm.1 (.inl j)) hd
    omega
  have hb : T ∈ allDoubled B A D := (mem_allDoubled_iff B A D T bd hAD).mpr ⟨hm,hd⟩
  have hB : ∃ j, T ∈ doubledAt B A D j := by
    unfold allDoubled at hb
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact ⟨j,hj⟩
  obtain ⟨j,hj⟩ := hB
  have hz := pendentExteriorWeight_inside_zero B A D T i a d0 (1/p) (1/q) bd hAD
    hdi hdD hao haA (fun z hz hzo => double_no_outside B A D T hd hz hzo)
  rw [pendentWeight,hz,add_zero]
  simp only [ordinaryWeight,classWeight,if_neg h0,ite_self,zero_add]
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro k _ hkj
    have hk : T ∉ doubledAt B A D k := fun h =>
      disjoint_left.mp (doubledAt_disjoint B A D bd hAD hkj) h hj
    simp [hk]
  · simp

theorem pendentWeight_forced
    (B : ι → Finset α) (A D T : Finset α) (i : ι) (a d0 : α) (p q : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hf : T ∈ bothChoices B A D) :
    pendentWeight B A D i a d0 p q T = 1 := by
  classical
  obtain ⟨hm,hc⟩ := (mem_bothChoices_iff B A D T bd).mp hf
  have hin (z : α) (hz : z ∈ T) : ¬ Outside B z := by
    intro hzo
    have h : T ∈ choiceSets B := (mem_filter.mp hf).1
    obtain ⟨j,hj⟩ := ((mem_choiceSets_iff B bd T).mp h).2 z hz
    exact hzo j hj
  have hb (j : ι) : T ∉ doubledAt B A D j := by
    intro ht
    have ha : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨j,mem_univ j,ht⟩
    have hd := ((mem_allDoubled_iff B A D T bd hAD).mp ha).2
    have hc' := double_card B A D T bd (fun j => hm.1 (.inl j)) hd
    omega
  have hz := pendentExteriorWeight_inside_zero B A D T i a d0 (1/p) (1/q) bd hAD
    hdi hdD hao haA hin
  rw [pendentWeight,hz,add_zero]
  simp [ordinaryWeight,classWeight,hf,hb]

theorem pendentWeight_nonforced
    (B : ι → Finset α) (A D T : Finset α) (i : ι) (a d0 : α) (p q : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hq : 0 < q) (hqp : q ≤ p) (hm : MinHit (Lists B A D) T)
    (hf : T ∉ bothChoices B A D) :
    pendentWeight B A D i a d0 p q T ≤ 1/q := by
  classical
  have hpq := one_div_le_one_div_of_le hq hqp
  by_cases hd : Double B A D T
  · rw [pendentWeight_double B A D T i a d0 p q bd hAD hdi hdD hao haA hm hd]
    exact hpq
  · have hb (j : ι) : T ∉ doubledAt B A D j := by
      intro ht
      have hh : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨j,mem_univ j,ht⟩
      exact hd ((mem_allDoubled_iff B A D T bd hAD).mp hh).2
    by_cases hn : T ∈ pendentNormal B A D d0
    · have hnot := ((mem_pendentNormal B A D T d0).mp hn).2
      have hs : T ∉ pendentSpecial B A D i a d0 := fun h =>
        hnot ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp h).2.2.1
      simpa [pendentWeight,ordinaryWeight,pendentExteriorWeight,classWeight,hf,hb,hn,hs] using hpq
    · by_cases hs : T ∈ pendentSpecial B A D i a d0
      · simp [pendentWeight,ordinaryWeight,pendentExteriorWeight,classWeight,hf,hb,hn,hs]
      · simp [pendentWeight,ordinaryWeight,pendentExteriorWeight,classWeight,hf,hb,hn,hs,hq.le]

theorem pendent_interior_capacity
    (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d0 : α) (p q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hR : R.card = Fintype.card ι) (hin : ∀ z ∈ R, ¬ Outside B z)
    (hs : 6 ≤ Fintype.card ι) (hq : q = Fintype.card ι-2) (hqp : q ≤ p)
    (eA : (exteriorPalette B A).card ≤ 1) (eD : (exteriorPalette B D).card ≤ 1)
    (aLoc : ∀ j, (B j ∩ A).card ≤ 2) (dLoc : ∀ j, (B j ∩ D).card ≤ 2)
    (rLoc : ∀ j, (neutralBlocks B A D j).card ≤ p) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      pendentWeight B A D i a d0 (p:ℝ) (q:ℝ) T else 0) ≤ 1 := by
  classical
  let S := extensions (targetUniverse B A D) R
  let w := pendentWeight B A D i a d0 (p:ℝ) (q:ℝ)
  have he : (∑ T ∈ targetUniverse B A D, if R ⊆ T then w T else 0) =
      ∑ T ∈ S, w T := by rw [show S = (targetUniverse B A D).filter (R ⊆ ·) from rfl,sum_filter]
  change (∑ T ∈ targetUniverse B A D, if R ⊆ T then w T else 0) ≤ 1
  rw [he]
  have hS : ∀ T ∈ S, R ⊆ T ∧ MinHit (Lists B A D) T := by
    intro T ht
    obtain ⟨ht,inc⟩ := (mem_extensions _ R T).mp ht
    exact ⟨inc,(mem_targetUniverse_iff B A D T bd hAD).mp ht⟩
  have hposq : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hqpR : (q:ℝ) ≤ p := by exact_mod_cast hqp
  have hqR : (q:ℝ) = (Fintype.card ι : ℝ)-2 := by
    simpa only [Nat.cast_sub (show 2 ≤ Fintype.card ι by omega),Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n:ℝ)) hq
  have hb (T : Finset α) (ht : T ∈ S) (hf : T ∉ bothChoices B A D) :
      w T ≤ 1/(q:ℝ) :=
    pendentWeight_nonforced B A D T i a d0 p q bd hAD hdi hdD hao haA hposq hqpR (hS T ht).2 hf
  have hUnit : ∀ T ∈ S, w T ≤ 1 := by
    intro T ht
    by_cases hf : T ∈ bothChoices B A D
    · exact (pendentWeight_forced B A D T i a d0 p q bd hAD hdi hdD hao haA hf).le
    · exact (hb T ht hf).trans (by
        have h1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q by omega)
        exact (div_le_iff₀ hposq).mpr (by simpa using h1))
  have small (hc : S.card ≤ 1) : (∑ T ∈ S,w T) ≤ 1 := by
    have hh := sum_le_sum hUnit
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (by exact_mod_cast hc)
  have nonforced (miss : ¬ Hits (Lists B A D) R) (T : Finset α) (ht : T ∈ S) :
      T ∉ bothChoices B A D := by
    intro hf
    obtain ⟨hm,hc⟩ := (mem_bothChoices_iff B A D T bd).mp hf
    have hh : R = T := eq_of_subset_of_card_le (hS T ht).1 (by rw [hc,hR])
    exact miss (hh.symm ▸ hm.1)
  by_cases full : ∀ j, Meet R (B j)
  · by_cases hA : Meet R A
    · by_cases hD : Meet R D
      · apply small
        have hh : S ⊆ {R} := by
          intro T ht
          have e := hit_both_full_eq B A D R T full hA hD (hS T ht).1 (hS T ht).2
          exact mem_singleton.mpr e.symm
        exact (card_le_card hh).trans (by simp)
      · obtain ⟨x,hx,hxa⟩ := hA
        obtain ⟨j,hj⟩ : ∃ j, x ∈ B j := by
          by_contra! h
          exact hin x hx h
        have missD := fun h => hD ((meet_iff_not_disjoint R D).2 h)
        have exD : (D.filter (Outside B)).card ≤ 1 := eD
        apply le_of_lt (one_center_minimal_capacity B A D R S bd j hR full hin hx hxa hj
          (by by_contra h; exact missD h) hS exD (dLoc j) (Fintype.card ι) hs w ?_)
        intro T ht
        rw [← hqR]
        exact hb T ht (nonforced (fun h => hD (h (.inr true))) T ht)
    · by_cases hD : Meet R D
      · obtain ⟨x,hx,hxd⟩ := hD
        obtain ⟨j,hj⟩ : ∃ j, x ∈ B j := by
          by_contra! h
          exact hin x hx h
        have missA : Disjoint R A := by by_contra h; exact hA ((meet_iff_not_disjoint R A).2 h)
        have exA : (A.filter (Outside B)).card ≤ 1 := eA
        have swapped : ∀ T ∈ S, R ⊆ T ∧ MinHit (Lists B D A) T := by
          intro T ht
          exact ⟨(hS T ht).1,minimal_swap_centers B A D T (hS T ht).2⟩
        apply le_of_lt (one_center_minimal_capacity B D A R S bd j hR full hin hx hxd hj
          missA swapped exA (aLoc j) (Fintype.card ι) hs w ?_)
        intro T ht
        rw [← hqR]
        exact hb T ht (nonforced (fun h => hA (h (.inr false))) T ht)
      · have ma : Disjoint R A := by by_contra h; exact hA ((meet_iff_not_disjoint R A).2 h)
        have md : Disjoint R D := by by_contra h; exact hD ((meet_iff_not_disjoint R D).2 h)
        apply small
        exact neither_center_unique B A D R S bd hAD hR full ma md eA eD hS
  · obtain ⟨j,hj⟩ : ∃ j, ¬ Meet R (B j) := by simpa only [not_forall] using full
    have miss : Disjoint R (B j) := by
      by_contra h
      exact hj ((meet_iff_not_disjoint R (B j)).2 h)
    have hDbl (T : Finset α) (ht : T ∈ S) : Double B A D T := by
      obtain ⟨inc,hm⟩ := hS T ht
      apply (classify B A D T bd hm).resolve_left
      intro reg
      have hh := omitted_eq_exterior B A D R T bd hR inc reg
      have hzero : (R.filter (Outside B)).card = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr fun x hx => hin x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      have hpos : 0 < (Finset.univ.filter (fun k => Disjoint R (B k))).card :=
        card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,miss⟩⟩
      omega
    have hh : ∀ T ∈ S, R ⊆ T ∧ (∀ j, Meet T (B j)) ∧ Double B A D T := by
      intro T ht
      exact ⟨(hS T ht).1,fun j => (hS T ht).2.1 (.inl j),hDbl T ht⟩
    calc
      _ = ∑ _T ∈ S, (1:ℝ)/(p:ℝ) := by
        apply sum_congr rfl
        intro T ht
        exact pendentWeight_double B A D T i a d0 p q bd hAD hdi hdD hao haA (hS T ht).2 (hDbl T ht)
      _ ≤ 1 := doubled_mass_capacity B A D R S bd j miss hR hh p (by omega) (rLoc j)

/-- The two branches give one unit capacity for every right list of
    the relevant size. All palette conditions stay explicit. -/
theorem pendent_full_capacity
    (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d0 : α) (p q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hR : R.card = Fintype.card ι) (hs : 6 ≤ Fintype.card ι)
    (hq : q = Fintype.card ι-2) (hqp : q ≤ p)
    (eA : exteriorPalette B A = {a}) (eD : (exteriorPalette B D).card ≤ 1)
    (aLoc : ∀ j, (B j ∩ A).card ≤ 2) (dLoc : ∀ j, (B j ∩ D).card ≤ 2)
    (piv : ∀ z ∈ B i, z ∈ D → z=d0)
    (pLoc : ∀ j, (withoutColor B d0 j \ A).card ≤ p)
    (qLoc : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ q)
    (rLoc : ∀ j, (neutralBlocks B A D j).card ≤ p) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      pendentWeight B A D i a d0 (p:ℝ) (q:ℝ) T else 0) ≤ 1 := by
  by_cases hout : ∃ z ∈ R, Outside B z
  · exact pendent_any_exterior_capacity B A D R i a d0 p q bd hAD hdi hdD hao haA
      eA hR (by omega) (by omega) piv pLoc qLoc hout
  · exact pendent_interior_capacity B A D R i a d0 p q bd hAD hdi hdD hao haA hR
      (fun z hz hzo => hout ⟨z,hz,hzo⟩) hs hq hqp (by simp [eA]) eD aLoc dLoc rLoc

theorem pendent_weight_nonneg
    (B : ι → Finset α) (A D T : Finset α) (i : ι) (a d0 : α) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ pendentWeight B A D i a d0 p q T := by
  have hc (X : Finset (Finset α)) (c : ℝ) (h : 0 ≤ c) :
      0 ≤ classWeight X c T := by
    unfold classWeight
    split
    · exact h
    · exact le_rfl
  unfold pendentWeight ordinaryWeight pendentExteriorWeight
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg (hc _ _ zero_le_one) (hc _ _ le_rfl))
          (hc _ _ le_rfl))
        (hc _ _ le_rfl))
      (sum_nonneg fun _ _ => hc _ _ (one_div_nonneg.mpr hp)))
    (add_nonneg (hc _ _ (one_div_nonneg.mpr hp)) (hc _ _ (one_div_nonneg.mpr hq)))

/-- The actual weighted cover certificate for E₁. Capacity is proved,
    and the four local product identities for total mass are explicit. -/
theorem pendent_cover_at_least_U
    (B : ι → Finset α) (A D : Finset α) (i : ι) (a d0 : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hs : 4 ≤ m) (hsize : Fintype.card ι = m+2)
    (eA : exteriorPalette B A = {a}) (eD : (exteriorPalette B D).card ≤ 1)
    (aLoc : ∀ j, (B j ∩ A).card ≤ 2) (dLoc : ∀ j, (B j ∩ D).card ≤ 2)
    (piv : ∀ z ∈ B i, z ∈ D → z=d0)
    (pLoc : ∀ j, (withoutColor B d0 j \ A).card ≤ m+1)
    (qLoc : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ m)
    (rLoc : ∀ j, (neutralBlocks B A D j).card ≤ m+1)
    (hF : ((bothChoices B A D).card:ℝ) =
      ((m:ℝ)+2)^(m+2) - ((m:ℝ)+2)*((m:ℝ)+1)^(m+1) -
      ((m:ℝ)+1)^(m+2) + ((m:ℝ)+1)*(m:ℝ)^(m+1))
    (hD : ((allDoubled B A D).card:ℝ) = ((m:ℝ)+1)^2 * (m:ℝ)^m)
    (hN : ((pendentNormal B A D d0).card:ℝ) =
      ((m:ℝ)+1)*(((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)))
    (hS : ((pendentSpecial B A D i a d0).card:ℝ) = (m:ℝ)^(m+1))
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  rw [← pendent_total_of_classes B A D i a d0 m (by omega) bd hAD hdi hdD hao haA hF hD hN hS]
  refine XILONAI.SpecialProfiles.finite_cover_certificate cover (targetUniverse B A D)
    (fun R T => R ⊆ T) _ ?_ ?_ ?_
  · intro T _
    exact pendent_weight_nonneg B A D T i a d0 _ _ (by positivity) (by positivity)
  · intro T ht
    exact hcover T ((mem_targetUniverse_iff B A D T bd hAD).mp ht)
  · intro R hr
    simpa only [Nat.cast_add,Nat.cast_one] using
      pendent_full_capacity B A D R i a d0 (m+1) m bd hAD hdi hdD hao haA
        (hcard R hr) (by omega) (by omega) (by omega) eA eD aLoc dLoc piv pLoc qLoc rLoc

/-- The two remaining E₁ cardinalities follow from its local incidence
    sizes; no precomputed count of actual transversals is used. -/
theorem pendent_forced_and_doubled
    (B : ι → Finset α) (A D : Finset α) (i : ι) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hn : Fintype.card ι = m+2)
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+1)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (z0 : (B i ∩ A).card = 0)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1) :
    ((bothChoices B A D).card:ℝ) =
      ((m:ℝ)+2)^(m+2) - ((m:ℝ)+2)*((m:ℝ)+1)^(m+1) -
      ((m:ℝ)+1)^(m+2) + ((m:ℝ)+1)*(m:ℝ)^(m+1) ∧
    ((allDoubled B A D).card:ℝ) = ((m:ℝ)+1)^2 * (m:ℝ)^m := by
  classical
  constructor
  · have hA := prod_one_pivot (fun j => (B j \ A).card) i (m+1) aS
    have hN := prod_one_pivot (fun j => (neutralBlocks B A D j).card) i m rS
    rw [a0,hn] at hA
    rw [r0,hn] at hN
    have hc := count_bothChoices B A D bd
    change _ = _ + ∏ j,(neutralBlocks B A D j).card at hc
    rw [hA,hN] at hc
    simp only [bs,dS,prod_const,card_univ,hn] at hc
    have hR := congrArg (fun n : ℕ => (n:ℝ)) hc
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hR
    rw [show m+2-1=m+1 by omega] at hR
    simp only [Nat.cast_one] at hR
    linarith
  · have hterm (j : ι) (hj : j ≠ i) : (doubledAt B A D j).card = (m+1)*m^m := by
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
    have htotal : (allDoubled B A D).card = (m+1)^2*m^m := by
      unfold allDoubled
      rw [card_biUnion (fun j _ k _ h => doubledAt_disjoint B A D bd hAD h)]
      rw [← add_sum_erase Finset.univ (fun j => (doubledAt B A D j).card) (mem_univ i)]
      have hzero : (doubledAt B A D i).card = 0 := by
        rw [doubledAt_card B A D i bd hAD,z0,zero_mul,zero_mul]
      rw [hzero,zero_add]
      rw [show (∑ j ∈ (Finset.univ : Finset ι).erase i,(doubledAt B A D j).card) =
          ∑ _j ∈ (Finset.univ : Finset ι).erase i,(m+1)*m^m from
            sum_congr rfl (fun j hj => hterm j (mem_erase.mp hj).1)]
      simp [card_erase_of_mem (mem_univ i),hn,pow_two,Nat.mul_assoc]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using
      congrArg (fun n : ℕ => (n:ℝ)) htotal

/-- E₁ certificate stated with local incidence sizes, not with
    assumptions about the number or total weights of transversals. -/
theorem pendent_cover_from_incidence
    (B : ι → Finset α) (A D : Finset α) (i : ι) (a d0 : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hs : 4 ≤ m) (hn : Fintype.card ι = m+2)
    (eA : exteriorPalette B A = {a}) (eD : (exteriorPalette B D).card ≤ 1)
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+1)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (z0 : (B i ∩ A).card = 0)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1)
    (piv : ∀ z ∈ B i, z ∈ D → z=d0)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  have ps (j : ι) : (withoutColor B d0 j \ A).card = m+1 := by
    by_cases hj : j=i
    · subst j
      have hh : (withoutColor B d0 i \ A) = ((B i \ A).erase d0) := by
        ext z
        simp [withoutColor]
        tauto
      rw [hh,card_erase_of_mem (mem_sdiff.mpr ⟨hdi,fun h => disjoint_left.mp hAD h hdD⟩),a0]
      omega
    · have hnot : d0 ∉ B j := fun h => disjoint_left.mp (bd hj) h hdi
      rw [withoutColor,erase_eq_of_notMem hnot,aS j hj]
  have haL (j : ι) : (B j ∩ A).card ≤ 2 := by
    by_cases hj : j=i
    · simp [hj,z0]
    · simp [aMark j hj]
  have hdL (j : ι) : (B j ∩ D).card ≤ 2 := by
    by_cases hj : j=i
    · subst j
      have hh : B i ∩ D ⊆ {d0} := by
        intro z hz
        exact mem_singleton.mpr (piv z (mem_inter.mp hz).1 (mem_inter.mp hz).2)
      exact (card_le_card hh).trans (by simp)
    · simp [dMark j hj]
  have hrL (j : ι) : (neutralBlocks B A D j).card ≤ m+1 := by
    by_cases hj : j=i
    · simp [hj,r0]
    · simp [rS j hj]
  obtain ⟨hf,hd⟩ :=
    pendent_forced_and_doubled B A D i m bd hAD hn bs a0 aS dS r0 rS z0 aMark dMark
  have nn := pendent_three_counts B A D i a d0 (m+1) m bd hAD hdi hdD hao haA eA
    (by simpa using a0) aS r0 rS ps
  dsimp only at nn
  rw [hn,show m+2-1=m+1 by omega] at nn
  have hhN := congrArg (fun n : ℕ => (n:ℝ)) nn.1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at hhN
  have hN : ((pendentNormal B A D d0).card:ℝ) =
      ((m:ℝ)+1)*(((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)) := by linarith
  have hS : ((pendentSpecial B A D i a d0).card:ℝ) = (m:ℝ)^(m+1) := by
    simpa only [Nat.cast_pow] using congrArg (fun n : ℕ => (n:ℝ)) nn.2.1
  exact pendent_cover_at_least_U B A D i a d0 m bd hAD hdi hdD hao haA hs hn eA eD
    haL hdL piv (fun j => (ps j).le) (fun j h => (rS j h).le)
    hrL hf hd hN hS cover hcard hcover

#print axioms pendentWeight_double
#print axioms pendentWeight_forced
#print axioms pendentWeight_nonforced
#print axioms pendent_interior_capacity
#print axioms pendent_full_capacity
#print axioms pendent_cover_at_least_U
#print axioms pendent_forced_and_doubled
#print axioms pendent_cover_from_incidence
end XILONAI.Transversals
