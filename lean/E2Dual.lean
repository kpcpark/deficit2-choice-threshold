import E2Construction

namespace XILONAI.Transversals
open Finset
set_option maxHeartbeats 1200000
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

noncomputable def e2Weight (B : ι → Finset α) (A D : Finset α) (s q : ℝ) :
    Finset α → ℝ :=
  ordinaryWeight B A D 1 (1/s) (1/s) (1/(s*q)) (fun _ => 1/s)

theorem two_geometry (B : ι → Finset α) (A D T : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (ht : T ∈ twoExternal B A D) : Regular B A D T := by
  obtain ⟨hm,a,ha,_,_,_,_,ho,_⟩ := (mem_twoExternal_iff B A D T bd hAD).mp ht
  exact (classify B A D T bd hm).resolve_right (fun h => double_no_outside B A D T h ha ho)

theorem one_two_incompatible (B : ι → Finset α) (A D T : Finset α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h1 : T ∈ oneATargets B A D) (h2 : T ∈ twoExternal B A D) : False := by
  obtain ⟨_,x,_,hx,_,unique⟩ := (mem_oneATargets_iff B A D T bd hAD).mp h1
  obtain ⟨_,_,_,d,hd,_,hdd,_,hdo⟩ := (mem_twoExternal_iff B A D T bd hAD).mp h2
  exact disjoint_left.mp hAD hx ((unique d hd hdo) ▸ hdd)

theorem one_one_incompatible (B : ι → Finset α) (A D T : Finset α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h1 : T ∈ oneATargets B A D) (h2 : T ∈ oneATargets B D A) : False := by
  obtain ⟨_,x,_,hx,_,unique⟩ := (mem_oneATargets_iff B A D T bd hAD).mp h1
  obtain ⟨_,d,hd,hdd,hdo,_⟩ := (mem_oneATargets_iff B D A T bd hAD.symm).mp h2
  exact disjoint_left.mp hAD hx ((unique d hd hdo) ▸ hdd)

theorem forced_no_outside (B : ι → Finset α) (A D T : Finset α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k))
    (hf : T ∈ bothChoices B A D) {a : α} (ha : a ∈ T) (hao : Outside B a) : False := by
  classical
  have hh : T ∈ choiceSets B := (mem_filter.mp hf).1
  obtain ⟨j,hj⟩ := ((mem_choiceSets_iff B bd T).mp hh).2 a ha
  exact hao j hj

theorem e2Weight_double (B : ι → Finset α) (A D T : Finset α) (s q : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hm : MinHit (Lists B A D) T) (hd : Double B A D T) :
    e2Weight B A D s q T = 1/s := by
  classical
  have hc := double_card B A D T bd (fun j => hm.1 (.inl j)) hd
  have h0 : T ∉ bothChoices B A D := fun h => by
    have hh := ((mem_bothChoices_iff B A D T bd).mp h).2
    omega
  have h1 (X Y : Finset α) (d : Disjoint X Y) : T ∉ oneATargets B X Y := by
    intro ht
    obtain ⟨_,a,ha,_,ho,_⟩ := (mem_oneATargets_iff B X Y T bd d).mp ht
    exact double_no_outside B A D T hd ha ho
  have h2 : T ∉ twoExternal B A D := by
    intro ht
    obtain ⟨_,a,ha,_,_,_,_,ho,_⟩ := (mem_twoExternal_iff B A D T bd hAD).mp ht
    exact double_no_outside B A D T hd ha ho
  have hu : T ∈ allDoubled B A D := (mem_allDoubled_iff B A D T bd hAD).mpr ⟨hm,hd⟩
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
  simp only [e2Weight,ordinaryWeight,classWeight,if_neg h0,if_neg (h1 A D hAD),
    if_neg (h1 D A hAD.symm),if_neg h2,zero_add]
  rw [sum_eq_single j]
  · simp [hj]
  · intro k _ hkj
    have hk : T ∉ doubledAt B A D k := fun h =>
      disjoint_left.mp (doubledAt_disjoint B A D bd hAD hkj) h hj
    simp [hk]
  · simp

theorem sum_e2_incidence (B : ι → Finset α) (A D R : Finset α) (s q : ℝ) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then e2Weight B A D s q T else 0) =
      ((extensions (bothChoices B A D) R).card:ℝ) +
      ((extensions (oneATargets B A D) R).card:ℝ)*(1/s) +
      ((extensions (oneATargets B D A) R).card:ℝ)*(1/s) +
      ((extensions (twoExternal B A D) R).card:ℝ)*(1/(s*q)) +
      ∑ i, ((extensions (doubledAt B A D i) R).card:ℝ)*(1/s) := by
  classical
  let U := targetUniverse B A D
  have h0 : extensions (bothChoices B A D) R ⊆ U := by
    intro T ht
    have hh := ((mem_extensions _ R T).mp ht).1
    simp [U,targetUniverse,hh]
  have hA : extensions (oneATargets B A D) R ⊆ U := by
    intro T ht
    have hh := ((mem_extensions _ R T).mp ht).1
    simp [U,targetUniverse,hh]
  have hD : extensions (oneATargets B D A) R ⊆ U := by
    intro T ht
    have hh := ((mem_extensions _ R T).mp ht).1
    simp [U,targetUniverse,hh]
  have h2 : extensions (twoExternal B A D) R ⊆ U := by
    intro T ht
    have hh := ((mem_extensions _ R T).mp ht).1
    simp [U,targetUniverse,hh]
  have hB (i : ι) : extensions (doubledAt B A D i) R ⊆ U := by
    intro T ht
    have hh : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨i,mem_univ i,((mem_extensions _ R T).mp ht).1⟩
    simp [U,targetUniverse,hh]
  change (∑ T ∈ U, if R ⊆ T then e2Weight B A D s q T else 0) = _
  rw [← mul_one ((extensions (bothChoices B A D) R).card:ℝ), ← sum_classWeight _ _ h0,
    ← sum_classWeight _ _ hA,← sum_classWeight _ _ hD,← sum_classWeight _ _ h2]
  have hsum : (∑ i, ((extensions (doubledAt B A D i) R).card:ℝ)*(1/s)) =
      ∑ T ∈ U, ∑ i, classWeight (extensions (doubledAt B A D i) R) (1/s) T := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (sum_classWeight _ _ (hB i) _).symm
  rw [hsum]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : R ⊆ T
  · simp [e2Weight,ordinaryWeight,classWeight,h]
  · simp [classWeight,h]

theorem e2Weight_forced (B : ι → Finset α) (A D T : Finset α) (s q : ℝ)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (hf : T ∈ bothChoices B A D) : e2Weight B A D s q T = 1 := by
  classical
  obtain ⟨hm,hc⟩ := (mem_bothChoices_iff B A D T bd).mp hf
  have h1 (X Y : Finset α) (h : Disjoint X Y) : T ∉ oneATargets B X Y := by
    intro ht
    obtain ⟨_,x,hx,_,ho,_⟩ := (mem_oneATargets_iff B X Y T bd h).mp ht
    exact forced_no_outside B A D T bd hf hx ho
  have h2 : T ∉ twoExternal B A D := by
    intro ht
    obtain ⟨_,x,hx,_,_,_,_,ho,_⟩ := (mem_twoExternal_iff B A D T bd hAD).mp ht
    exact forced_no_outside B A D T bd hf hx ho
  have hb (j : ι) : T ∉ doubledAt B A D j := by
    intro ht
    have h : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨j,mem_univ j,ht⟩
    have hh := double_card B A D T bd (fun j => hm.1 (.inl j))
      ((mem_allDoubled_iff B A D T bd hAD).mp h).2
    omega
  simp [e2Weight,ordinaryWeight,classWeight,hf,h1 A D hAD,h1 D A hAD.symm,h2,hb]

theorem e2Weight_nonforced (B : ι → Finset α) (A D T : Finset α) (s q : ℝ)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (hq : 0 < q) (hqs : q ≤ s) (h1q : 1 ≤ q)
    (hm : MinHit (Lists B A D) T) (hf : T ∉ bothChoices B A D) :
    e2Weight B A D s q T ≤ 1/q := by
  classical
  have hp := one_div_le_one_div_of_le hq hqs
  have hprod : 1/(s*q) ≤ 1/q := one_div_le_one_div_of_le hq (by
    have hh : 1*q ≤ s*q := mul_le_mul_of_nonneg_right (h1q.trans hqs) hq.le
    simpa using hh)
  by_cases hd : Double B A D T
  · rw [e2Weight_double B A D T s q bd hAD hm hd]
    exact hp
  · have hb (j : ι) : T ∉ doubledAt B A D j := by
      intro ht
      have hh : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨j,mem_univ j,ht⟩
      exact hd ((mem_allDoubled_iff B A D T bd hAD).mp hh).2
    by_cases hA : T ∈ oneATargets B A D
    · have hD : T ∉ oneATargets B D A := fun h => one_one_incompatible B A D T bd hAD hA h
      have h2 : T ∉ twoExternal B A D := fun h => one_two_incompatible B A D T bd hAD hA h
      simpa [e2Weight,ordinaryWeight,classWeight,hf,hb,hA,hD,h2] using hp
    · by_cases hD : T ∈ oneATargets B D A
      · have h2 : T ∉ twoExternal B A D := by
          intro h
          obtain ⟨_,x,hx,_,_,hxa,_,hxo,_⟩ := (mem_twoExternal_iff B A D T bd hAD).mp h
          obtain ⟨_,d,_,hd,_,u⟩ := (mem_oneATargets_iff B D A T bd hAD.symm).mp hD
          exact disjoint_left.mp hAD ((u x hx hxo) ▸ hxa) hd
        simpa [e2Weight,ordinaryWeight,classWeight,hf,hb,hA,hD,h2] using hp
      · by_cases h2 : T ∈ twoExternal B A D
        · simpa [e2Weight,ordinaryWeight,classWeight,hf,hb,hA,hD,h2] using hprod
        · simp [e2Weight,ordinaryWeight,classWeight,hf,hb,hA,hD,h2,hq.le]

theorem e2_interior_capacity
    (B : ι → Finset α) (A D R : Finset α) (q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (hin : ∀ z ∈ R, ¬ Outside B z)
    (hs : 6 ≤ Fintype.card ι) (hq : q = Fintype.card ι-2) 
    (eA : (exteriorPalette B A).card ≤ 1) (eD : (exteriorPalette B D).card ≤ 1)
    (aLoc : ∀ j, (B j ∩ A).card ≤ 2) (dLoc : ∀ j, (B j ∩ D).card ≤ 2)
    (rLoc : ∀ j, (neutralBlocks B A D j).card ≤ Fintype.card ι) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      e2Weight B A D (Fintype.card ι : ℝ) (q:ℝ) T else 0) ≤ 1 := by
  classical
  let S := extensions (targetUniverse B A D) R
  let w := e2Weight B A D (Fintype.card ι : ℝ) (q:ℝ)
  have he : (∑ T ∈ targetUniverse B A D, if R ⊆ T then w T else 0) =
      ∑ T ∈ S, w T := by rw [show S = (targetUniverse B A D).filter (R ⊆ ·) from rfl,sum_filter]
  change (∑ T ∈ targetUniverse B A D, if R ⊆ T then w T else 0) ≤ 1
  rw [he]
  have hS : ∀ T ∈ S, R ⊆ T ∧ MinHit (Lists B A D) T := by
    intro T ht
    obtain ⟨ht,inc⟩ := (mem_extensions _ R T).mp ht
    exact ⟨inc,(mem_targetUniverse_iff B A D T bd hAD).mp ht⟩
  have hposq : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hqpR : (q:ℝ) ≤ Fintype.card ι := by exact_mod_cast (show q ≤ Fintype.card ι by omega)
  have hqR : (q:ℝ) = (Fintype.card ι : ℝ)-2 := by
    simpa only [Nat.cast_sub (show 2 ≤ Fintype.card ι by omega),Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n:ℝ)) hq
  have hb (T : Finset α) (ht : T ∈ S) (hf : T ∉ bothChoices B A D) :
      w T ≤ 1/(q:ℝ) :=
    e2Weight_nonforced B A D T (Fintype.card ι) q bd hAD hposq hqpR (by exact_mod_cast (show 1 ≤ q by omega)) (hS T ht).2 hf
  have hUnit : ∀ T ∈ S, w T ≤ 1 := by
    intro T ht
    by_cases hf : T ∈ bothChoices B A D
    · exact (e2Weight_forced B A D T (Fintype.card ι) q bd hAD hf).le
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
      _ = ∑ _T ∈ S, (1:ℝ)/(Fintype.card ι : ℝ) := by
        apply sum_congr rfl
        intro T ht
        exact e2Weight_double B A D T (Fintype.card ι) q bd hAD (hS T ht).2 (hDbl T ht)
      _ ≤ 1 := doubled_mass_capacity B A D R S bd j miss hR hh (Fintype.card ι) (by omega) (rLoc j)

theorem two_omitted (B : ι → Finset α) (A D R T : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (hR : R.card = Fintype.card ι) (inc : R ⊆ T) (reg : Regular B A D T)
    {a d : α} (ha : a ∈ R) (hd : d ∈ R) (hao : Outside B a) (hdo : Outside B d)
    (had : a ≠ d) : ∃ j k, j ≠ k ∧ Disjoint R (B j) ∧ Disjoint R (B k) := by
  classical
  have he := omitted_eq_exterior B A D R T bd hR inc reg
  have hh : 1 < (R.filter (Outside B)).card := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ha,hao⟩,d,mem_filter.mpr ⟨hd,hdo⟩,had⟩
  rw [← he] at hh
  obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp hh
  exact ⟨j,k,hjk,(mem_filter.mp hj).2,(mem_filter.mp hk).2⟩

theorem two_external_exact_markers (B : ι → Finset α) (A D T : Finset α) (a d : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (ht : T ∈ twoExternal B A D) : a ∈ T ∧ d ∈ T := by
  obtain ⟨_,x,hx,y,hy,hxA,hyD,hxo,hyo⟩ := (mem_twoExternal_iff B A D T bd hAD).mp ht
  have ex := (mem_exteriorPalette B A x).mpr ⟨hxA,hxo⟩
  have ey := (mem_exteriorPalette B D y).mpr ⟨hyD,hyo⟩
  rw [eA,mem_singleton] at ex
  rw [eD,mem_singleton] at ey
  exact ⟨ex ▸ hx,ey ▸ hy⟩

theorem e2_side_counts (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (ha : a ∈ R) (hR : R.card = Fintype.card ι) (hs : 6 ≤ Fintype.card ι)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (hB : ∀ j, (B j).card ≤ Fintype.card ι)
    (hQ : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ Fintype.card ι-2)
    (hLoc : ∀ j, (B j ∩ D).card ≤ 2) :
    let n := Fintype.card ι
    let q := n-2
    ((extensions (oneATargets B A D) R).card:ℝ)*(1/(n:ℝ)) +
      ((extensions (twoExternal B A D) R).card:ℝ)*(1/((n:ℝ)*(q:ℝ))) ≤ 1 := by
  classical
  dsimp only
  let n := Fintype.card ι
  let q := n-2
  let N := extensions (oneATargets B A D) R
  let S := extensions (twoExternal B A D) R
  change (N.card:ℝ)*(1/(n:ℝ))+(S.card:ℝ)*(1/((n:ℝ)*(q:ℝ))) ≤ 1
  obtain ⟨haA,hao⟩ := (mem_exteriorPalette B A a).mp (by simp [eA])
  obtain ⟨hdD,hdo⟩ := (mem_exteriorPalette B D d).mp (by simp [eD])
  have had : a ≠ d := fun h => disjoint_left.mp hAD haA (h.symm ▸ hdD)
  have hn : 0 < n := by omega
  have hq : 0 < q := by omega
  have hns (j : ι) : (neutralBlocks B A D j).card ≤ n :=
    (card_le_card (sdiff_subset : neutralBlocks B A D j ⊆ B j)).trans (hB j)
  have hgeo (T : Finset α) (ht : T ∈ S) :
      R ⊆ T ∧ Regular B A D T ∧ a ∈ T ∧ d ∈ T := by
    obtain ⟨ht2,inc⟩ := (mem_extensions _ R T).mp ht
    obtain ⟨ha,hd⟩ := two_external_exact_markers B A D T a d bd hAD eA eD ht2
    exact ⟨inc,two_geometry B A D T bd hAD ht2,ha,hd⟩
  have hgeoN (T : Finset α) (ht : T ∈ N) :
      R ⊆ T ∧ Regular B A D T ∧ Meet T D ∧ ∀ x ∈ T, x ∈ D → ¬ Outside B x := by
    obtain ⟨ht1,inc⟩ := (mem_extensions _ R T).mp ht
    obtain ⟨hm,b,_,hb,_,unique⟩ := (mem_oneATargets_iff B A D T bd hAD).mp ht1
    refine ⟨inc,(oneA_geometry B A D T bd hAD ht1).1,hm.1 (.inr true),?_⟩
    exact fun x hx hxD ho => disjoint_left.mp hAD hb ((unique x hx ho) ▸ hxD)
  have onlyTwo (hN : N = ∅) (hS : S.card ≤ n*q) :
      (N.card:ℝ)*(1/(n:ℝ))+(S.card:ℝ)*(1/((n:ℝ)*(q:ℝ))) ≤ 1 := by
    rw [hN]
    have hh := uniform_mass_of_card_le S (n*q) (Nat.mul_pos hn hq) hS
    simpa [nsmul_eq_mul,Nat.cast_mul] using hh
  have onlyOne (hS : S = ∅) (hN : N.card ≤ n) :
      (N.card:ℝ)*(1/(n:ℝ))+(S.card:ℝ)*(1/((n:ℝ)*(q:ℝ))) ≤ 1 := by
    rw [hS]
    have hh := uniform_mass_of_card_le N n hn hN
    simpa [nsmul_eq_mul] using hh
  by_cases hdr : d ∈ R
  · have hN0 : N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun T ht => (hgeoN T ht).2.2.2 d ((hgeoN T ht).1 hdr) hdD hdo
    apply onlyTwo hN0
    by_cases hS : S.Nonempty
    · obtain ⟨T,ht⟩ := hS
      obtain ⟨inc,reg,_,_⟩ := hgeo T ht
      obtain ⟨j,k,hjk,hj,hk⟩ := two_omitted B A D R T bd hR inc reg ha hdr hao hdo had
      have hh := two_exterior_card B A D R S bd hAD j k hjk hj hk hR ha hdr haA hdD hao hdo
        (fun T ht => ⟨(hgeo T ht).1,(hgeo T ht).2.1⟩)
      apply hh.trans
      change (neutralBlocks B A D j).card * (neutralBlocks B A D k).card ≤ n*q
      by_cases hi : j = i
      · exact Nat.mul_le_mul (hns j) (hQ k (fun h => hjk (hi.trans h.symm)))
      · rw [Nat.mul_comm ((neutralBlocks B A D j).card)]
        exact Nat.mul_le_mul (hns k) (hQ j hi)
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp
  · by_cases hitD : Meet R D
    · obtain ⟨b,hb,hbD⟩ := hitD
      have hbo : ¬ Outside B b := by
        intro h
        have hh := (mem_exteriorPalette B D b).mpr ⟨hbD,h⟩
        rw [eD,mem_singleton] at hh
        exact hdr (hh ▸ hb)
      have hS0 : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T ht
        obtain ⟨inc,reg,_,hdt⟩ := hgeo T ht
        have pD := exterior_private_D B A D T hAD reg hdt hdD hdo
        exact hdr (pD.2 b (inc hb) hbD ▸ hb)
      apply onlyOne hS0
      by_cases hN : N.Nonempty
      · obtain ⟨T,ht⟩ := hN
        obtain ⟨j,miss⟩ := has_omitted B A D R T bd hR (hgeoN T ht).1 (hgeoN T ht).2.1 ha hao
        exact (one_exterior_already_hits_card B A D R N bd hAD j miss hR ha haA hao hb hbD hbo
          (fun T ht => ⟨(hgeoN T ht).1,(hgeoN T ht).2.1⟩)).trans
            ((card_le_card sdiff_subset).trans (hB j))
      · rw [not_nonempty_iff_eq_empty.mp hN]
        simp
    · by_cases hAny : (N ∪ S).Nonempty
      · obtain ⟨T,ht⟩ := hAny
        have hrt : R ⊆ T ∧ Regular B A D T := by
          rcases mem_union.mp ht with h | h
          · exact ⟨(hgeoN T h).1,(hgeoN T h).2.1⟩
          · exact ⟨(hgeo T h).1,(hgeo T h).2.1⟩
        obtain ⟨j,miss⟩ := has_omitted B A D R T bd hR hrt.1 hrt.2 ha hao
        have md : Disjoint R D := by by_contra h; exact hitD ((meet_iff_not_disjoint R D).2 h)
        have hN := one_exterior_missing_D_card B A D R N bd hAD j miss hR ha haA hao md hgeoN
        have hS := second_exterior_card B A D R S bd hAD j miss hR ha haA hao md
          (fun T ht => ⟨(hgeo T ht).1,(hgeo T ht).2.1,d,(hgeo T ht).2.2.2,hdD,hdo⟩)
        change S.card ≤ (neutralBlocks B A D j).card * (exteriorPalette B D).card at hS
        simp only [eD,card_singleton,mul_one] at hS
        have hh := one_exterior_mixed_capacity N S n (neutralBlocks B A D j).card (n*q)
          hs (Nat.mul_pos hn hq) (Nat.mul_le_mul_right q (hns j)) (hN.trans (hLoc j)) hS
        exact (by simpa [nsmul_eq_mul,Nat.cast_mul] using hh.le)
      · have hN : N = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun T ht => hAny ⟨T,mem_union_left _ ht⟩
        have hS : S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun T ht => hAny ⟨T,mem_union_right _ ht⟩
        simp [hN,hS]

theorem twoExternal_swap (B : ι → Finset α) (A D : Finset α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D) :
    twoExternal B D A = twoExternal B A D := by
  ext T
  rw [mem_twoExternal_iff B D A T bd hAD.symm,mem_twoExternal_iff B A D T bd hAD]
  constructor
  · rintro ⟨hm,d,hdt,a,hat,hdD,haA,hdo,hao⟩
    exact ⟨minimal_swap_centers B D A T hm,a,hat,d,hdt,haA,hdD,hao,hdo⟩
  · rintro ⟨hm,a,hat,d,hdt,haA,hdD,hao,hdo⟩
    exact ⟨minimal_swap_centers B A D T hm,d,hdt,a,hat,hdD,haA,hdo,hao⟩

theorem e2_exterior_capacity (B : ι → Finset α) (A D R : Finset α)
    (i : ι) (a d : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (hs : 6 ≤ Fintype.card ι)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (hB : ∀ j, (B j).card ≤ Fintype.card ι)
    (hQ : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ Fintype.card ι-2)
    (hLocA : ∀ j, (B j ∩ A).card ≤ 2) (hLocD : ∀ j, (B j ∩ D).card ≤ 2)
    (ex : ∃ z ∈ R, Outside B z) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      e2Weight B A D (Fintype.card ι : ℝ) ((Fintype.card ι-2 : ℕ):ℝ) T else 0) ≤ 1 := by
  classical
  obtain ⟨z,hz,hzo⟩ := ex
  obtain ⟨haA,hao⟩ := (mem_exteriorPalette B A a).mp (by simp [eA])
  obtain ⟨hdD,hdo⟩ := (mem_exteriorPalette B D d).mp (by simp [eD])
  have had : a ≠ d := fun h => disjoint_left.mp hAD haA (h.symm ▸ hdD)
  have f0 : extensions (bothChoices B A D) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨h,inc⟩ := (mem_extensions _ R T).mp ht
    exact forced_no_outside B A D T bd h (inc hz) hzo
  have b0 (j : ι) : extensions (doubledAt B A D j) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨h,inc⟩ := (mem_extensions _ R T).mp ht
    have hh : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨j,mem_univ j,h⟩
    exact double_no_outside B A D T ((mem_allDoubled_iff B A D T bd hAD).mp hh).2 (inc hz) hzo
  have one0 (X Y : Finset α) (x : α) (hXY : Disjoint X Y)
      (exX : exteriorPalette B X = {x}) (hn : z ≠ x) :
      extensions (oneATargets B X Y) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨h,inc⟩ := (mem_extensions _ R T).mp ht
    obtain ⟨_,u,_,hu,hout,unique⟩ := (mem_oneATargets_iff B X Y T bd hXY).mp h
    have hu' := (mem_exteriorPalette B X u).mpr ⟨hu,hout⟩
    rw [exX,mem_singleton] at hu'
    exact hn ((unique z (inc hz) hzo).trans hu')
  rw [sum_e2_incidence,f0]
  simp only [b0,card_empty,Nat.cast_zero,zero_mul,sum_const_zero,add_zero,zero_add]
  by_cases ha : z=a
  · rw [one0 D A d hAD.symm eD (fun h => had (ha.symm.trans h))]
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
    exact e2_side_counts B A D R i a d bd hAD (ha ▸ hz) hR hs eA eD hB hQ hLocD
  · by_cases hd : z=d
    · rw [one0 A D a hAD eA ha]
      simp only [card_empty,Nat.cast_zero,zero_mul,zero_add]
      have hh := e2_side_counts B D A R i d a bd hAD.symm (hd ▸ hz) hR hs eD eA hB
        (fun j hj => by simpa [neutralBlocks,union_comm D A] using hQ j hj) hLocA
      rwa [twoExternal_swap B A D bd hAD] at hh
    · have h2 : extensions (twoExternal B A D) R = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T ht
        obtain ⟨h,inc⟩ := (mem_extensions _ R T).mp ht
        obtain ⟨hat,hdt⟩ := two_external_exact_markers B A D T a d bd hAD eA eD h
        have reg := two_geometry B A D T bd hAD h
        have pa := exterior_private_A B A D T hAD reg hat haA hao
        have pd := exterior_private_D B A D T hAD reg hdt hdD hdo
        rcases reg.2 z (inc hz) hzo with h | h
        · exact ha (pa.2 z (inc hz) h.1)
        · exact hd (pd.2 z (inc hz) h.1)
      simp [one0 A D a hAD eA ha,one0 D A d hAD.symm eD hd,h2]

theorem e2Weight_nonneg (B : ι → Finset α) (A D T : Finset α) (s q : ℝ)
    (hs : 0 ≤ s) (hq : 0 ≤ q) : 0 ≤ e2Weight B A D s q T := by
  have hc (X : Finset (Finset α)) (c : ℝ) (h : 0 ≤ c) :
      0 ≤ classWeight X c T := by
    unfold classWeight
    split
    · exact h
    · exact le_rfl
  unfold e2Weight ordinaryWeight
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg (hc _ _ zero_le_one) (hc _ _ (one_div_nonneg.mpr hs)))
        (hc _ _ (one_div_nonneg.mpr hs)))
      (hc _ _ (one_div_nonneg.mpr (mul_nonneg hs hq))))
    (sum_nonneg fun _ _ => hc _ _ (one_div_nonneg.mpr hs))

/-- The E₂ lower certificate: the local block data determine mass,
    and each right list obeys the dual capacity on actual minimal targets. -/
theorem e2_cover_lower (B : ι → Finset α) (A D : Finset α) (i : ι) (a d : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hiA : Disjoint (B i) A) (hiD : Disjoint (B i) D)
    (hs : 4 ≤ m) (hn : Fintype.card ι = m+2)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2) (d0 : (B i \ D).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, j ≠ i → (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+2)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  have za : B i ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp hiA
  have zd : B i ∩ D = ∅ := disjoint_iff_inter_eq_empty.mp hiD
  have mass := e2_ordinaryMass B A D i a d m (by omega) bd hAD hn eA eD bs a0 d0
    aS dS r0 rS (by simp [za]) aMark dMark
  change (∑ T ∈ targetUniverse B A D, e2Weight B A D ((m:ℝ)+2) (m:ℝ) T) =
    XILONAI.SpecialProfiles.U m at mass
  rw [← mass]
  refine XILONAI.SpecialProfiles.finite_cover_certificate cover (targetUniverse B A D)
    (fun R T => R ⊆ T) _ ?_ ?_ ?_
  · intro T ht
    exact e2Weight_nonneg B A D T _ _ (by positivity) (by positivity)
  · intro T ht
    exact hcover T ((mem_targetUniverse_iff B A D T bd hAD).mp ht)
  · intro R hr
    have ha (j : ι) : (B j ∩ A).card ≤ 2 := by
      by_cases h : j=i
      · simp [h,za]
      · simp [aMark j h]
    have hd (j : ι) : (B j ∩ D).card ≤ 2 := by
      by_cases h : j=i
      · simp [h,zd]
      · simp [dMark j h]
    have hb (j : ι) : (B j).card ≤ Fintype.card ι := by rw [bs j,hn]
    have hq (j : ι) (h : j ≠ i) : (neutralBlocks B A D j).card ≤ Fintype.card ι-2 := by
      rw [rS j h,hn]
      omega
    have htr : Fintype.card ι-2 = m := by rw [hn]; omega
    by_cases h : ∃ z ∈ R, Outside B z
    · have hh := e2_exterior_capacity B A D R i a d bd hAD (hcard R hr) (by omega)
        eA eD hb hq ha hd h
      rw [htr,hn] at hh
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hh
    · have hh := e2_interior_capacity B A D R m bd hAD (hcard R hr)
        (fun z hz hzo => h ⟨z,hz,hzo⟩) (by omega) htr.symm
        (by simp [eA]) (by simp [eD])
        ha hd (fun j => (card_le_card (sdiff_subset : neutralBlocks B A D j ⊆ B j)).trans (hb j))
      simpa only [hn,Nat.cast_add,Nat.cast_ofNat] using hh

/-- The fixed-coordinate cover is optimal for the entire E₂ profile. -/
theorem e2RightFamily_optimal (B : ι → Finset α) (A D : Finset α) (i f : ι) (a d : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hfi : f ≠ i) (hiA : Disjoint (B i) A) (hiD : Disjoint (B i) D)
    (hs : 4 ≤ m) (hn : Fintype.card ι = m+2)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2) (d0 : (B i \ D).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, j ≠ i → (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+2)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1) :
    let S := e2RightFamily B A D i f a d
    ((S.card:ℝ) = XILONAI.SpecialProfiles.U m) ∧
    (∀ R ∈ S, R.card = Fintype.card ι) ∧
    (∀ T, MinHit (Lists B A D) T → ∃ R ∈ S, R ⊆ T) := by
  dsimp only
  have haA := ((mem_exteriorPalette B A a).mp (by simp [eA])).1
  have hdD := ((mem_exteriorPalette B D d).mp (by simp [eD])).1
  have hC : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ e2RightFamily B A D i f a d, R ⊆ T :=
    fun T h => e2RightFamily_covers B A D T i f a d bd hAD haA hdD eA eD hiA hiD h
  have hS : ∀ R ∈ e2RightFamily B A D i f a d, R.card = Fintype.card ι :=
    fun R h => e2RightFamily_size B A D R i f a d bd haA hdD hAD hfi (by omega) h
  refine ⟨le_antisymm ?_ ?_,hS,hC⟩
  · exact e2RightFamily_card_le B A D i f a d m bd hAD hfi hn bs a0 d0 aS dS r0 rS aMark dMark
  · exact e2_cover_lower B A D i a d m bd hAD hiA hiD hs hn eA eD bs a0 d0 aS dS
      r0 rS aMark dMark _ hS hC

#print axioms e2Weight_double
#print axioms sum_e2_incidence
#print axioms e2_interior_capacity
#print axioms e2_side_counts
#print axioms e2_exterior_capacity
#print axioms e2_cover_lower
#print axioms e2RightFamily_optimal
end XILONAI.Transversals
