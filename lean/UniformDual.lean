import E2Dual

namespace XILONAI.Transversals
open Finset
set_option maxHeartbeats 1200000
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

noncomputable def uniformWeight (B : ι → Finset α) (A D : Finset α) (s p M : ℝ) :
    Finset α → ℝ :=
  ordinaryWeight B A D 1 (1/s) (1/s) (1/M) (fun _=>1/p)

theorem uniformWeight_double (B : ι → Finset α) (A D T : Finset α) (s p M : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hm : MinHit (Lists B A D) T) (hd : Double B A D T) :
    uniformWeight B A D s p M T = 1/p := by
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
  simp only [uniformWeight,ordinaryWeight,classWeight,if_neg h0,if_neg (h1 A D hAD),
    if_neg (h1 D A hAD.symm),if_neg h2,zero_add]
  rw [sum_eq_single j]
  · simp [hj]
  · intro k _ hkj
    have hk : T ∉ doubledAt B A D k := fun h =>
      disjoint_left.mp (doubledAt_disjoint B A D bd hAD hkj) h hj
    simp [hk]
  · simp

theorem sum_uniform_incidence (B : ι → Finset α) (A D R : Finset α) (s p M : ℝ) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then uniformWeight B A D s p M T else 0) =
      ((extensions (bothChoices B A D) R).card:ℝ) +
      ((extensions (oneATargets B A D) R).card:ℝ)*(1/s) +
      ((extensions (oneATargets B D A) R).card:ℝ)*(1/s) +
      ((extensions (twoExternal B A D) R).card:ℝ)*(1/M) +
      ∑ i, ((extensions (doubledAt B A D i) R).card:ℝ)*(1/p) := by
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
  change (∑ T ∈ U, if R ⊆ T then uniformWeight B A D s p M T else 0) = _
  rw [← mul_one ((extensions (bothChoices B A D) R).card:ℝ), ← sum_classWeight _ _ h0,
    ← sum_classWeight _ _ hA,← sum_classWeight _ _ hD,← sum_classWeight _ _ h2]
  have hsum : (∑ i, ((extensions (doubledAt B A D i) R).card:ℝ)*(1/p)) =
      ∑ T ∈ U, ∑ i, classWeight (extensions (doubledAt B A D i) R) (1/p) T := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (sum_classWeight _ _ (hB i) _).symm
  rw [hsum]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : R ⊆ T
  · simp [uniformWeight,ordinaryWeight,classWeight,h]
  · simp [classWeight,h]

theorem uniformWeight_forced (B : ι → Finset α) (A D T : Finset α) (s p M : ℝ)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (hf : T ∈ bothChoices B A D) : uniformWeight B A D s p M T = 1 := by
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
  simp [uniformWeight,ordinaryWeight,classWeight,hf,h1 A D hAD,h1 D A hAD.symm,h2,hb]

theorem uniformWeight_nonforced (B : ι → Finset α) (A D T : Finset α) (s p M q : ℝ)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (hq : 0 < q) (hqs : q ≤ s) (hqp : q ≤ p) (hqM : q ≤ M)
    (hm : MinHit (Lists B A D) T) (hf : T ∉ bothChoices B A D) :
    uniformWeight B A D s p M T ≤ 1/q := by
  classical
  have hp := one_div_le_one_div_of_le hq hqs
  have hprod : 1/M ≤ 1/q := one_div_le_one_div_of_le hq hqM
  by_cases hd : Double B A D T
  · rw [uniformWeight_double B A D T s p M bd hAD hm hd]
    exact one_div_le_one_div_of_le hq hqp
  · have hb (j : ι) : T ∉ doubledAt B A D j := by
      intro ht
      have hh : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨j,mem_univ j,ht⟩
      exact hd ((mem_allDoubled_iff B A D T bd hAD).mp hh).2
    by_cases hA : T ∈ oneATargets B A D
    · have hD : T ∉ oneATargets B D A := fun h => one_one_incompatible B A D T bd hAD hA h
      have h2 : T ∉ twoExternal B A D := fun h => one_two_incompatible B A D T bd hAD hA h
      simpa [uniformWeight,ordinaryWeight,classWeight,hf,hb,hA,hD,h2] using hp
    · by_cases hD : T ∈ oneATargets B D A
      · have h2 : T ∉ twoExternal B A D := by
          intro h
          obtain ⟨_,x,hx,_,_,hxa,_,hxo,_⟩ := (mem_twoExternal_iff B A D T bd hAD).mp h
          obtain ⟨_,d,_,hd,_,u⟩ := (mem_oneATargets_iff B D A T bd hAD.symm).mp hD
          exact disjoint_left.mp hAD ((u x hx hxo) ▸ hxa) hd
        simpa [uniformWeight,ordinaryWeight,classWeight,hf,hb,hA,hD,h2] using hp
      · by_cases h2 : T ∈ twoExternal B A D
        · simpa [uniformWeight,ordinaryWeight,classWeight,hf,hb,hA,hD,h2] using hprod
        · simp [uniformWeight,ordinaryWeight,classWeight,hf,hb,hA,hD,h2,hq.le]

theorem uniform_interior_capacity
    (B : ι → Finset α) (A D R : Finset α) (p M q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (hin : ∀ z ∈ R, ¬ Outside B z)
    (hs : 6 ≤ Fintype.card ι) (hq : q = Fintype.card ι-2) (hqp : q ≤ p) (hqM : q ≤ M)
    (eA : (exteriorPalette B A).card ≤ 1) (eD : (exteriorPalette B D).card ≤ 1)
    (aLoc : ∀ j, (B j ∩ A).card ≤ 2) (dLoc : ∀ j, (B j ∩ D).card ≤ 2)
    (rLoc : ∀ j, (neutralBlocks B A D j).card ≤ p) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      uniformWeight B A D (Fintype.card ι : ℝ) (p:ℝ) (M:ℝ) T else 0) ≤ 1 := by
  classical
  let S := extensions (targetUniverse B A D) R
  let w := uniformWeight B A D (Fintype.card ι : ℝ) (p:ℝ) (M:ℝ)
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
    uniformWeight_nonforced B A D T (Fintype.card ι) p M q bd hAD hposq hqpR
      (by exact_mod_cast hqp) (by exact_mod_cast hqM) (hS T ht).2 hf
  have hUnit : ∀ T ∈ S, w T ≤ 1 := by
    intro T ht
    by_cases hf : T ∈ bothChoices B A D
    · exact (uniformWeight_forced B A D T (Fintype.card ι) p M bd hAD hf).le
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
        exact uniformWeight_double B A D T (Fintype.card ι) p M bd hAD (hS T ht).2 (hDbl T ht)
      _ ≤ 1 := doubled_mass_capacity B A D R S bd j miss hR hh p (by omega) (rLoc j)

theorem uniform_side_counts (B : ι → Finset α) (A D R : Finset α) (a d : α) (M : ℕ) (hM : 0 < M)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (ha : a ∈ R) (hR : R.card = Fintype.card ι) (hs : 6 ≤ Fintype.card ι)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (hB : ∀ j, (B j).card ≤ Fintype.card ι)
    (hpair : ∀ j k, j ≠ k → (neutralBlocks B A D j).card * (neutralBlocks B A D k).card ≤ M)
    (hgap : ∀ j, (neutralBlocks B A D j).card * (Fintype.card ι-2) ≤ M)
    (hLoc : ∀ j, (B j ∩ D).card ≤ 2) :
    let n := Fintype.card ι
    let q := n-2
    ((extensions (oneATargets B A D) R).card:ℝ)*(1/(n:ℝ)) +
      ((extensions (twoExternal B A D) R).card:ℝ)*(1/(M:ℝ)) ≤ 1 := by
  classical
  dsimp only
  let n := Fintype.card ι
  let q := n-2
  let N := extensions (oneATargets B A D) R
  let S := extensions (twoExternal B A D) R
  change (N.card:ℝ)*(1/(n:ℝ))+(S.card:ℝ)*(1/(M:ℝ)) ≤ 1
  obtain ⟨haA,hao⟩ := (mem_exteriorPalette B A a).mp (by simp [eA])
  obtain ⟨hdD,hdo⟩ := (mem_exteriorPalette B D d).mp (by simp [eD])
  have had : a ≠ d := fun h => disjoint_left.mp hAD haA (h.symm ▸ hdD)
  have hn : 0 < n := by omega
  have hq : 0 < q := by omega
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
  have onlyTwo (hN : N = ∅) (hS : S.card ≤ M) :
      (N.card:ℝ)*(1/(n:ℝ))+(S.card:ℝ)*(1/(M:ℝ)) ≤ 1 := by
    rw [hN]
    have hh := uniform_mass_of_card_le S M hM hS
    simpa [nsmul_eq_mul,Nat.cast_mul] using hh
  have onlyOne (hS : S = ∅) (hN : N.card ≤ n) :
      (N.card:ℝ)*(1/(n:ℝ))+(S.card:ℝ)*(1/(M:ℝ)) ≤ 1 := by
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
      exact hh.trans (hpair j k hjk)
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
        have hh := one_exterior_mixed_capacity N S n (neutralBlocks B A D j).card M
          hs hM (hgap j) (hN.trans (hLoc j)) hS
        exact (by simpa [nsmul_eq_mul,Nat.cast_mul] using hh.le)
      · have hN : N = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun T ht => hAny ⟨T,mem_union_left _ ht⟩
        have hS : S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun T ht => hAny ⟨T,mem_union_right _ ht⟩
        simp [hN,hS]

theorem uniform_exterior_capacity (B : ι → Finset α) (A D R : Finset α)
    (a d : α) (p M : ℕ) (hM : 0 < M)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (hs : 6 ≤ Fintype.card ι)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (hB : ∀ j, (B j).card ≤ Fintype.card ι)
    (hpair : ∀ j k, j ≠ k → (neutralBlocks B A D j).card * (neutralBlocks B A D k).card ≤ M)
    (hgap : ∀ j, (neutralBlocks B A D j).card * (Fintype.card ι-2) ≤ M)
    (hLocA : ∀ j, (B j ∩ A).card ≤ 2) (hLocD : ∀ j, (B j ∩ D).card ≤ 2)
    (ex : ∃ z ∈ R, Outside B z) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      uniformWeight B A D (Fintype.card ι : ℝ) (p:ℝ) (M:ℝ) T else 0) ≤ 1 := by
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
  rw [sum_uniform_incidence,f0]
  simp only [b0,card_empty,Nat.cast_zero,zero_mul,sum_const_zero,add_zero,zero_add]
  by_cases ha : z=a
  · rw [one0 D A d hAD.symm eD (fun h => had (ha.symm.trans h))]
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
    exact uniform_side_counts B A D R a d M hM bd hAD (ha ▸ hz) hR hs eA eD hB hpair hgap hLocD
  · by_cases hd : z=d
    · rw [one0 A D a hAD eA ha]
      simp only [card_empty,Nat.cast_zero,zero_mul,zero_add]
      have hh := uniform_side_counts B D A R d a M hM bd hAD.symm (hd ▸ hz) hR hs eD eA hB
        (fun j k hj => by simpa [neutralBlocks,union_comm D A] using hpair j k hj)
        (fun j => by simpa [neutralBlocks,union_comm D A] using hgap j) hLocA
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

theorem uniform_exterior_load_zero (B : ι → Finset α) (A D R : Finset α) (s p M : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (eA : exteriorPalette B A = ∅) (eD : exteriorPalette B D = ∅)
    (ex : ∃ z ∈ R, Outside B z) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then uniformWeight B A D s p M T else 0) = 0 := by
  classical
  obtain ⟨z,hz,hzo⟩ := ex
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
  have one0 (X Y : Finset α) (hXY : Disjoint X Y) (exX : exteriorPalette B X = ∅) :
      extensions (oneATargets B X Y) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨_,u,_,hu,hout,_⟩ :=
      (mem_oneATargets_iff B X Y T bd hXY).mp ((mem_extensions _ R T).mp ht).1
    have he := (mem_exteriorPalette B X u).mpr ⟨hu,hout⟩
    rw [exX] at he
    exact notMem_empty _ he
  have h2 : extensions (twoExternal B A D) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨_,x,_,_,_,hxA,_,hxo,_⟩ :=
      (mem_twoExternal_iff B A D T bd hAD).mp ((mem_extensions _ R T).mp ht).1
    have he := (mem_exteriorPalette B A x).mpr ⟨hxA,hxo⟩
    rw [eA] at he
    exact notMem_empty _ he
  simp [sum_uniform_incidence,f0,b0,one0 A D hAD eA,one0 D A hAD.symm eD,h2]

theorem uniformWeight_nonneg (B : ι → Finset α) (A D T : Finset α) (s p M : ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hM : 0 ≤ M) :
    0 ≤ uniformWeight B A D s p M T := by
  have hc (X : Finset (Finset α)) (c : ℝ) (h : 0 ≤ c) :
      0 ≤ classWeight X c T := by
    unfold classWeight
    split
    · exact h
    · exact le_rfl
  unfold uniformWeight ordinaryWeight
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg (hc _ _ zero_le_one) (hc _ _ (one_div_nonneg.mpr hs)))
        (hc _ _ (one_div_nonneg.mpr hs)))
      (hc _ _ (one_div_nonneg.mpr hM)))
    (sum_nonneg fun _ _ => hc _ _ (one_div_nonneg.mpr hp))

theorem uniform_total_counts (B : ι → Finset α) (A D : Finset α) (s p M : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D) :
    (∑ T ∈ targetUniverse B A D, uniformWeight B A D s p M T) =
      ((bothChoices B A D).card:ℝ) +
      (((oneATargets B A D).card:ℝ)+((oneATargets B D A).card:ℝ))/s +
      ((twoExternal B A D).card:ℝ)/M + ((allDoubled B A D).card:ℝ)/p := by
  classical
  have hB : (allDoubled B A D).card = ∑ j,(doubledAt B A D j).card := by
    unfold allDoubled
    exact card_biUnion (fun j _ k _ h => doubledAt_disjoint B A D bd hAD h)
  rw [uniformWeight,sum_ordinaryWeight,← sum_mul,← Nat.cast_sum,← hB]
  ring

/-- A common capacity theorem for the three strict exceptional profiles:
    separate the neutral palette limit, the single-exterior weight and
    the double-exterior weight. -/
theorem uniform_cover_lower (B : ι → Finset α) (A D : Finset α) (p M : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hs : 6 ≤ Fintype.card ι)
    (hp : Fintype.card ι-2 ≤ p) (hM : Fintype.card ι-2 ≤ M)
    (hB : ∀ j, (B j).card ≤ Fintype.card ι)
    (hr : ∀ j, (neutralBlocks B A D j).card ≤ p)
    (hpair : ∀ j k, j ≠ k → (neutralBlocks B A D j).card * (neutralBlocks B A D k).card ≤ M)
    (hgap : ∀ j, (neutralBlocks B A D j).card * (Fintype.card ι-2) ≤ M)
    (ha : ∀ j, (B j ∩ A).card ≤ 2) (hd : ∀ j, (B j ∩ D).card ≤ 2)
    (e : (exteriorPalette B A = ∅ ∧ exteriorPalette B D = ∅) ∨
      ∃ a d, exteriorPalette B A = {a} ∧ exteriorPalette B D = {d})
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) :
    (∑ T ∈ targetUniverse B A D,
      uniformWeight B A D (Fintype.card ι : ℝ) (p:ℝ) (M:ℝ) T) ≤ (cover.card:ℝ) := by
  classical
  have eA : (exteriorPalette B A).card ≤ 1 := by
    rcases e with ⟨h,_⟩ | ⟨_,_,h,_⟩ <;> simp [h]
  have eD : (exteriorPalette B D).card ≤ 1 := by
    rcases e with ⟨_,h⟩ | ⟨_,_,_,h⟩ <;> simp [h]
  refine XILONAI.SpecialProfiles.finite_cover_certificate cover (targetUniverse B A D)
    (fun R T => R ⊆ T) _ ?_ ?_ ?_
  · intro T ht
    exact uniformWeight_nonneg B A D T _ _ _ (by positivity) (by positivity) (by positivity)
  · intro T ht
    exact hcover T ((mem_targetUniverse_iff B A D T bd hAD).mp ht)
  · intro R hR
    by_cases h : ∃ z ∈ R, Outside B z
    · rcases e with ⟨eA,eD⟩ | ⟨a,d,eA,eD⟩
      · rw [uniform_exterior_load_zero B A D R _ _ _ bd hAD eA eD h]
        norm_num
      · exact uniform_exterior_capacity B A D R a d p M (by omega) bd hAD
          (hcard R hR) hs eA eD hB hpair hgap ha hd h
    · exact uniform_interior_capacity B A D R p M (Fintype.card ι-2) bd hAD
        (hcard R hR) (fun z hz hzo => h ⟨z,hz,hzo⟩) hs rfl hp hM eA eD ha hd hr

#print axioms uniform_interior_capacity
#print axioms uniform_exterior_capacity
#print axioms uniform_total_counts
#print axioms uniform_cover_lower
end XILONAI.Transversals
