import DecodeProfile
import CanonicalOptimal
import E1Construction
import E2Dual
import TwoPivot

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals
set_option linter.unusedSectionVars false
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

def inc (B : ι → Finset α) (A : Finset α) (i : ι) := (B i ∩ A).card
noncomputable def extMass (B : ι → Finset α) (A : Finset α) := (exteriorPalette B A).card
noncomputable def blockProfile (B : ι → Finset α) (A D : Finset α) : Case :=
  (extMass B A, extMass B D, sorted (irregularRows Finset.univ (inc B A) (inc B D)))

private theorem trim_card (B : ι → Finset α) (A : Finset α) (i : ι) :
    (B i \ A).card + inc B A i = (B i).card :=
  card_sdiff_add_card_inter _ _

private theorem neutral_card (B : ι → Finset α) (A D : Finset α) (i : ι)
    (h : Disjoint A D) :
    (neutralBlocks B A D i).card + inc B A i + inc B D i = (B i).card := by
  have H := card_sdiff_add_card_inter (B i) (A ∪ D)
  rw [inter_union_distrib_left,card_union_of_disjoint
    (h.mono (inter_subset_right (s₁ := B i)) (inter_subset_right (s₁ := B i)))] at H
  unfold inc neutralBlocks
  omega

private theorem incOne (B : ι → Finset α) (A : Finset α) (i : ι)
    (h : inc B A i = 1) : ∃ a, B i ∩ A = {a} :=
  card_eq_one.mp h

private theorem incZero (B : ι → Finset α) (A : Finset α) (i : ι)
    (h : inc B A i = 0) : Disjoint (B i) A :=
  disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)

private theorem extOne (B : ι → Finset α) (A : Finset α) (h : extMass B A = 1) :
    ∃ a, exteriorPalette B A = {a} :=
  card_eq_one.mp h

private theorem extZero (B : ι → Finset α) (A : Finset α) (h : extMass B A = 0) :
    exteriorPalette B A = ∅ :=
  card_eq_zero.mp h

private theorem canonical_card_lower (B : ι → Finset α) (A D : Finset α)
    (a d : ι → α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (as : ∀ j, B j ∩ A = {a j}) (ds : ∀ j, B j ∩ D = {d j})
    (ea : exteriorPalette B A = ∅) (ed : exteriorPalette B D = ∅)
    (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card = m+2)
    (aS : ∀ j, (B j \ A).card = m+1) (dS : ∀ j, (B j \ D).card = m+1)
    (rS : ∀ j, (neutralBlocks B A D j).card = m)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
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
    simp only [card_empty,Nat.cast_zero,zero_div,add_zero,Nat.cast_mul,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow]
    simpa using XILONAI.SpecialProfiles.canonical_mass m (by omega)
  have lower := uniform_cover_lower B A D m (m^2) bd hAD (by omega) (by omega)
    (by rw [hn]; have h : m ≤ m*m := by
          simpa using Nat.mul_le_mul_right m (show 1≤m by omega)
        simpa [pow_two] using h)
    (fun j => (bs j).trans hn.symm |>.le) (fun j => (rS j).le)
    (fun j k _ => by rw [rS j,rS k,pow_two])
    (fun j => by rw [rS j,hn,show m+2-2=m by omega,pow_two])
    (fun j => by simp [as j]) (fun j => by simp [ds j])
    (Or.inl ⟨ea,ed⟩) cover hcard hcover
  rw [hn,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,hmass] at lower
  exact lower

theorem canonical_from_profile (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card=m+2)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h : blockProfile B A D=(0,0,[]))
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  obtain ⟨hea,hed,hr⟩ := (show extMass B A = 0 ∧ extMass B D = 0 ∧
    sorted (irregularRows Finset.univ (inc B A) (inc B D)) = [] by
      simpa only [blockProfile,Prod.mk.injEq] using h)
  have HI i := profile_nil Finset.univ _ _ hr i (mem_univ i)
  have ha i : inc B A i=1 := congrArg Prod.fst (HI i)
  have hd i : inc B D i=1 := congrArg Prod.snd (HI i)
  choose a as using fun i => incOne B A i (ha i)
  choose d ds using fun i => incOne B D i (hd i)
  exact canonical_card_lower B A D a d m bd hAD as ds (extZero B A hea)
    (extZero B D hed) hm hn bs
    (fun i => by have H := trim_card B A i; rw [ha i,bs i] at H; omega)
    (fun i => by have H := trim_card B D i; rw [hd i,bs i] at H; omega)
    (fun i => by have H := neutral_card B A D i hAD; rw [ha i,hd i,bs i] at H; omega)
    cover hcard hcover

theorem e1_from_profile (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card=m+2)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h : blockProfile B A D=(1,0,[(0,1)]))
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  obtain ⟨hea,hed,hr⟩ := (show extMass B A = 1 ∧ extMass B D = 0 ∧
    sorted (irregularRows Finset.univ (inc B A) (inc B D)) = [(0,1)] by
      simpa only [blockProfile,Prod.mk.injEq] using h)
  obtain ⟨i,_,hi,rest⟩ := profile_one Finset.univ _ _ (0,1) hr
  have haz : inc B A i=0 := congrArg Prod.fst hi
  have hd1 : inc B D i=1 := congrArg Prod.snd hi
  have ha k (hk : k≠i) : inc B A k=1 := congrArg Prod.fst (rest k (mem_univ k) hk)
  have hd k : inc B D k=1 := by
    by_cases hk : k=i
    · simpa [hk] using hd1
    · exact congrArg Prod.snd (rest k (mem_univ k) hk)
  obtain ⟨a,ea⟩ := extOne B A hea
  obtain ⟨d0,ds⟩ := incOne B D i hd1
  have has := (mem_exteriorPalette B A a).mp (by simp [ea])
  have hd0 : d0 ∈ B i ∩ D := by simp [ds]
  refine pendent_cover_from_incidence B A D i a d0 m bd hAD (mem_inter.mp hd0).1
    (mem_inter.mp hd0).2 has.2 has.1 hm hn ea (by change extMass B D ≤ 1; omega) bs
    ?_ ?_ ?_ ?_ ?_ haz ha (fun k _ => hd k) ?_ cover hcard hcover
  · have H := trim_card B A i; rw [haz,bs i] at H; omega
  · intro k hk; have H := trim_card B A k; rw [ha k hk,bs k] at H; omega
  · intro k; have H := trim_card B D k; rw [hd k,bs k] at H; omega
  · have H := neutral_card B A D i hAD; rw [haz,hd1,bs i] at H; omega
  · intro k hk; have H := neutral_card B A D k hAD; rw [ha k hk,hd k,bs k] at H; omega
  · intro z hz hzd
    have H := mem_inter.mpr ⟨hz,hzd⟩
    rwa [ds,mem_singleton] at H

theorem e2_from_profile (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card=m+2)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h : blockProfile B A D=(1,1,[(0,0)]))
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  obtain ⟨hea,hed,hr⟩ := (show extMass B A = 1 ∧ extMass B D = 1 ∧
    sorted (irregularRows Finset.univ (inc B A) (inc B D)) = [(0,0)] by
      simpa only [blockProfile,Prod.mk.injEq] using h)
  obtain ⟨i,_,hi,rest⟩ := profile_one Finset.univ _ _ (0,0) hr
  have haz : inc B A i=0 := congrArg Prod.fst hi
  have hdz : inc B D i=0 := congrArg Prod.snd hi
  have ha k (hk : k≠i) : inc B A k=1 := congrArg Prod.fst (rest k (mem_univ k) hk)
  have hd k (hk : k≠i) : inc B D k=1 := congrArg Prod.snd (rest k (mem_univ k) hk)
  obtain ⟨a,ea⟩ := extOne B A hea
  obtain ⟨d,ed⟩ := extOne B D hed
  refine e2_cover_lower B A D i a d m bd hAD (incZero B A i haz) (incZero B D i hdz)
    hm hn ea ed bs ?_ ?_ ?_ ?_ ?_ ?_ ha hd cover hcard hcover
  · have H := trim_card B A i; rw [haz,bs i] at H; omega
  · have H := trim_card B D i; rw [hdz,bs i] at H; omega
  · intro k hk; have H := trim_card B A k; rw [ha k hk,bs k] at H; omega
  · intro k hk; have H := trim_card B D k; rw [hd k hk,bs k] at H; omega
  · have H := neutral_card B A D i hAD; rw [haz,hdz,bs i] at H; omega
  · intro k hk; have H := neutral_card B A D k hAD; rw [ha k hk,hd k hk,bs k] at H; omega

theorem crossed_from_profile (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card=m+2)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h : blockProfile B A D=(1,1,[(0,1),(1,0)]))
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m < (cover.card:ℝ) := by
  classical
  obtain ⟨hea,hed,hr⟩ := (show extMass B A = 1 ∧ extMass B D = 1 ∧
    sorted (irregularRows Finset.univ (inc B A) (inc B D)) = [(0,1),(1,0)] by
      simpa only [blockProfile,Prod.mk.injEq] using h)
  obtain ⟨i,_,j,_,hij,hi,hj,rest⟩ := profile_two Finset.univ _ _ (0,1) (1,0) (by decide) hr
  have hai : inc B A i=0 := congrArg Prod.fst hi
  have hdi : inc B D i=1 := congrArg Prod.snd hi
  have haj : inc B A j=1 := congrArg Prod.fst hj
  have hdj : inc B D j=0 := congrArg Prod.snd hj
  have ha k (hki : k≠i) (hkj : k≠j) : inc B A k=1 := congrArg Prod.fst (rest k (mem_univ k) hki hkj)
  have hd k (hki : k≠i) (hkj : k≠j) : inc B D k=1 := congrArg Prod.snd (rest k (mem_univ k) hki hkj)
  obtain ⟨a,ea⟩ := extOne B A hea
  obtain ⟨d,ed⟩ := extOne B D hed
  refine (crossed_cover_from_incidence B A D i j a d m bd hAD hij hm hn ea ed bs
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hai hdj ?_ ?_ ?_ cover hcard hcover).2
  · have H := trim_card B A i; rw [hai,bs i] at H; omega
  · have H := trim_card B A j; rw [haj,bs j] at H; omega
  · have H := trim_card B D i; rw [hdi,bs i] at H; omega
  · have H := trim_card B D j; rw [hdj,bs j] at H; omega
  · intro k hki hkj; have H := trim_card B A k; rw [ha k hki hkj,bs k] at H; omega
  · intro k hki hkj; have H := trim_card B D k; rw [hd k hki hkj,bs k] at H; omega
  · have H := neutral_card B A D i hAD; rw [hai,hdi,bs i] at H; omega
  · have H := neutral_card B A D j hAD; rw [haj,hdj,bs j] at H; omega
  · intro k hki hkj; have H := neutral_card B A D k hAD; rw [ha k hki hkj,hd k hki hkj,bs k] at H; omega
  · intro k hki hkj
    change inc B A k * inc B D k = 1
    simp [ha k hki hkj,hd k hki hkj]
  · intro k
    change inc B A k ≤ 2
    by_cases hki : k=i
    · simp [hki,hai]
    by_cases hkj : k=j
    · simp [hkj,haj]
    · simp [ha k hki hkj]
  · intro k
    change inc B D k ≤ 2
    by_cases hki : k=i
    · simp [hki,hdi]
    by_cases hkj : k=j
    · simp [hkj,hdj]
    · simp [hd k hki hkj]

private theorem doubled_incidence (B : ι → Finset α) (A D : Finset α)
    (i j : ι) (hij : i≠j) (m : ℕ) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ k, (B k).card=m+2)
    (bd : Pairwise fun k l => Disjoint (B k) (B l)) (hAD : Disjoint A D)
    (ea : exteriorPalette B A = ∅) (ed : exteriorPalette B D = ∅)
    (hi : (inc B A i, inc B D i) = (0,1)) (hj : (inc B A j, inc B D j) = (2,1))
    (rest : ∀ k, k≠i → k≠j → (inc B A k, inc B D k) = (1,1))
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m < (cover.card:ℝ) := by
  classical
  have hai : inc B A i=0 := congrArg Prod.fst hi
  have hdi : inc B D i=1 := congrArg Prod.snd hi
  have haj : inc B A j=2 := congrArg Prod.fst hj
  have hdj : inc B D j=1 := congrArg Prod.snd hj
  have ha k (hki : k≠i) (hkj : k≠j) : inc B A k=1 := congrArg Prod.fst (rest k hki hkj)
  have hd k : inc B D k=1 := by
    by_cases hki : k=i
    · simp [hki,hdi]
    by_cases hkj : k=j
    · simp [hkj,hdj]
    · exact congrArg Prod.snd (rest k hki hkj)
  refine (doubled_cover_from_incidence B A D i j m bd hAD hij hm hn ea ed bs
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hai ?_ ?_ ?_ ?_ cover hcard hcover).2
  · have H := trim_card B A i; rw [hai,bs i] at H; omega
  · have H := trim_card B A j; rw [haj,bs j] at H; omega
  · intro k hki hkj; have H := trim_card B A k; rw [ha k hki hkj,bs k] at H; omega
  · intro k; have H := trim_card B D k; rw [hd k,bs k] at H; omega
  · have H := neutral_card B A D i hAD; rw [hai,hdi,bs i] at H; omega
  · have H := neutral_card B A D j hAD; rw [haj,hdj,bs j] at H; omega
  · intro k hki hkj; have H := neutral_card B A D k hAD; rw [ha k hki hkj,hd k,bs k] at H; omega
  · change inc B A j * inc B D j = 2
    simp [haj,hdj]
  · intro k hki hkj
    change inc B A k * inc B D k = 1
    simp [ha k hki hkj,hd k]
  · intro k
    change inc B A k ≤ 2
    by_cases hki : k=i
    · simp [hki,hai]
    by_cases hkj : k=j
    · simp [hkj,haj]
    · simp [ha k hki hkj]
  · intro k
    change inc B D k ≤ 2
    simp [hd k]

theorem doubled_from_profile (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card=m+2)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h : blockProfile B A D=(0,0,[(0,1),(2,1)]) ∨ blockProfile B A D=(0,0,[(1,0),(1,2)]))
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m < (cover.card:ℝ) := by
  classical
  rcases h with h | h
  · obtain ⟨hea,hed,hr⟩ := (show extMass B A = 0 ∧ extMass B D = 0 ∧
      sorted (irregularRows Finset.univ (inc B A) (inc B D)) = [(0,1),(2,1)] by
        simpa only [blockProfile,Prod.mk.injEq] using h)
    obtain ⟨i,_,j,_,hij,hi,hj,rest⟩ := profile_two Finset.univ _ _ (0,1) (2,1) (by decide) hr
    exact doubled_incidence B A D i j hij m hm hn bs bd hAD (extZero B A hea) (extZero B D hed)
      hi hj (fun k => rest k (mem_univ k)) cover hcard hcover
  · obtain ⟨hea,hed,hr⟩ := (show extMass B A = 0 ∧ extMass B D = 0 ∧
      sorted (irregularRows Finset.univ (inc B A) (inc B D)) = [(1,0),(1,2)] by
        simpa only [blockProfile,Prod.mk.injEq] using h)
    obtain ⟨i,_,j,_,hij,hi,hj,rest⟩ := profile_two Finset.univ _ _ (1,0) (1,2) (by decide) hr
    exact doubled_incidence B D A i j hij m hm hn bs bd hAD.symm (extZero B D hed) (extZero B A hea)
      (congrArg Prod.swap hi) (congrArg Prod.swap hj)
      (fun k hki hkj => congrArg Prod.swap (rest k (mem_univ k) hki hkj)) cover hcard
      ((cover_swap_centers B A D cover).mp hcover)

theorem special_from_profile (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card=m+2)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h : blockProfile B A D ∈ special)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  simp only [special,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h
  · exact canonical_from_profile B A D m hm hn bs bd hAD h cover hcard hcover
  · exact e2_from_profile B A D m hm hn bs bd hAD h cover hcard hcover
  · exact e1_from_profile B A D m hm hn bs bd hAD h cover hcard hcover
  · exact (crossed_from_profile B A D m hm hn bs bd hAD h cover hcard hcover).le
  · exact (doubled_from_profile B A D m hm hn bs bd hAD (.inl h) cover hcard hcover).le
  · exact (doubled_from_profile B A D m hm hn bs bd hAD (.inr h) cover hcard hcover).le

#print axioms special_from_profile
end XILONAI.LowCollision
