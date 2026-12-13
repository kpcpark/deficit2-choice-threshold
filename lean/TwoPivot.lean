import StrictMargins

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem prod_two_pivots (F : ι → ℕ) (i j : ι) (hij : i ≠ j) (c : ℕ)
    (h : ∀ k, k ≠ i → k ≠ j → F k = c) :
    (∏ k,F k) = F i * F j * c^(Fintype.card ι-2) := by
  rw [← mul_prod_erase Finset.univ F (mem_univ i)]
  have hj : j ∈ (Finset.univ : Finset ι).erase i := mem_erase.mpr ⟨hij.symm,mem_univ j⟩
  rw [← mul_prod_erase _ F hj,← Nat.mul_assoc]
  congr 1
  calc
    _ = ∏ _k ∈ ((Finset.univ : Finset ι).erase i).erase j,c :=
      prod_congr rfl fun k hk => h k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
    _ = _ := by
      rw [prod_const,card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ]
      congr 1

theorem neutral_product_erase_two_pivots (F : ι → ℕ) (i j k : ι)
    (hij : i≠j) (hki : k≠i) (hkj : k≠j) (c : ℕ)
    (h : ∀ l, l≠i → l≠j → F l=c) :
    (∏ l ∈ (Finset.univ : Finset ι).erase k,F l) = F i*F j*c^(Fintype.card ι-3) := by
  have hi : i ∈ (Finset.univ : Finset ι).erase k := mem_erase.mpr ⟨hki.symm,mem_univ i⟩
  have hj : j ∈ ((Finset.univ : Finset ι).erase k).erase i :=
    mem_erase.mpr ⟨hij.symm,mem_erase.mpr ⟨hkj.symm,mem_univ j⟩⟩
  rw [← mul_prod_erase _ F hi,← mul_prod_erase _ F hj,←Nat.mul_assoc]
  congr 1
  calc
    _ = ∏ _l ∈ (((Finset.univ : Finset ι).erase k).erase i).erase j,c :=
      prod_congr rfl fun l hl => h l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
    _ = _ := by
      rw [prod_const,card_erase_of_mem hj,card_erase_of_mem hi,
        card_erase_of_mem (mem_univ k),card_univ]
      congr 1

theorem neutral_product_erase_pivot (F : ι → ℕ) (i j : ι)
    (hij : i≠j) (c : ℕ) (h : ∀ l, l≠i → l≠j → F l=c) :
    (∏ l ∈ (Finset.univ : Finset ι).erase j,F l) = F i*c^(Fintype.card ι-2) := by
  have hi : i ∈ (Finset.univ : Finset ι).erase j := mem_erase.mpr ⟨hij,mem_univ i⟩
  rw [←mul_prod_erase _ F hi]
  congr 1
  calc
    _ = ∏ _l ∈ ((Finset.univ : Finset ι).erase j).erase i,c :=
      prod_congr rfl fun l hl => h l (mem_erase.mp hl).1 (mem_erase.mp (mem_erase.mp hl).2).1
    _ = _ := by
      rw [prod_const,card_erase_of_mem hi,card_erase_of_mem (mem_univ j),card_univ]
      congr 1

/-- Count doubled targets uniformly for both strict incidence profiles.
    The first pivot has no A colour. At the second pivot the product
    of center incidences is b, and the neutral count is r. -/
theorem strict_doubled_count (B : ι → Finset α) (A D : Finset α)
    (i j : ι) (m b r : ℕ) (hm : 0 < m)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hij : i ≠ j) (hn : Fintype.card ι = m+2)
    (hi : (neutralBlocks B A D i).card = m+1)
    (hj : (neutralBlocks B A D j).card = r)
    (hN : ∀ k, k≠i → k≠j → (neutralBlocks B A D k).card = m)
    (h0 : (B i ∩ A).card = 0)
    (hb : (B j ∩ A).card*(B j ∩ D).card = b)
    (h1 : ∀ k, k≠i → k≠j → (B k ∩ A).card*(B k ∩ D).card = 1) :
    (allDoubled B A D).card = (m+1)*(b+r)*m^m := by
  classical
  let F (k : ι) := (neutralBlocks B A D k).card
  let G (k : ι) := (doubledAt B A D k).card
  have Gform (k : ι) : G k = (B k ∩ A).card*(B k ∩ D).card *
      (∏ l ∈ (Finset.univ : Finset ι).erase k,F l) := by
    unfold G
    rw [doubledAt_card B A D k bd hAD]
    congr 1
    exact (Finset.prod_subtype (p := fun l : ι => l ≠ k) (Finset.univ.erase k) (by simp) F).symm
  have hGi : G i = 0 := by rw [Gform,h0,zero_mul,zero_mul]
  have hGj : G j = b*((m+1)*m^m) := by
    rw [Gform,hb,neutral_product_erase_pivot F i j hij m hN]
    have hFi : F i = m+1 := hi
    rw [hFi,hn,show m+2-2=m by omega]
  have hG (k : ι) (hki : k≠i) (hkj : k≠j) : G k = (m+1)*r*m^(m-1) := by
    rw [Gform,h1 k hki hkj,one_mul,neutral_product_erase_two_pivots F i j k hij hki hkj m hN]
    have hFi : F i = m+1 := hi
    have hFj : F j = r := hj
    rw [hFi,hFj,hn,show m+2-3=m-1 by omega]
  unfold allDoubled
  rw [card_biUnion (fun j _ k _ h => doubledAt_disjoint B A D bd hAD h)]
  change (∑ k,G k) = _
  rw [← add_sum_erase Finset.univ G (mem_univ i), hGi,zero_add]
  have hjmem : j ∈ (Finset.univ : Finset ι).erase i := mem_erase.mpr ⟨hij.symm,mem_univ j⟩
  rw [← add_sum_erase _ G hjmem,hGj]
  have he : (∑ k ∈ ((Finset.univ : Finset ι).erase i).erase j,G k) =
      ∑ _k ∈ ((Finset.univ : Finset ι).erase i).erase j,(m+1)*r*m^(m-1) :=
    sum_congr rfl fun k hk => hG k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  rw [he,sum_const,card_erase_of_mem hjmem,card_erase_of_mem (mem_univ i),card_univ,hn]
  simp only [show m+2-1-1=m by omega,nsmul_eq_mul,Nat.cast_id]
  have hpw : m*m^(m-1) = m^m := by rw [← pow_succ',show m-1+1=m by omega]
  calc
    _ = b*((m+1)*m^m)+(m+1)*r*(m*m^(m-1)) := by ring
    _ = _ := by rw [hpw]; ring

/-- The crossed (01,10) profile has a positive gap, from local
    incidence sizes alone; no global weight or capacity is assumed. -/
theorem crossed_cover_from_incidence (B : ι → Finset α) (A D : Finset α)
    (i j : ι) (a d : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hij : i≠j) (hs : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (bs : ∀ k, (B k).card = m+2)
    (ai : (B i \ A).card = m+2) (aj : (B j \ A).card = m+1)
    (di : (B i \ D).card = m+1) (dj : (B j \ D).card = m+2)
    (aS : ∀ k, k≠i → k≠j → (B k \ A).card = m+1)
    (dS : ∀ k, k≠i → k≠j → (B k \ D).card = m+1)
    (ri : (neutralBlocks B A D i).card = m+1)
    (rj : (neutralBlocks B A D j).card = m+1)
    (rS : ∀ k, k≠i → k≠j → (neutralBlocks B A D k).card = m)
    (z0 : (B i ∩ A).card = 0)
    (z1 : (B j ∩ D).card = 0)
    (h1 : ∀ k, k≠i → k≠j → (B k ∩ A).card*(B k ∩ D).card = 1)
    (ha : ∀ k, (B k ∩ A).card ≤ 2) (hd : ∀ k, (B k ∩ D).card ≤ 2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) :
    XILONAI.SpecialProfiles.U m + (m:ℝ)^(m+1)/((m:ℝ)+2) ≤ (cover.card:ℝ) ∧
      XILONAI.SpecialProfiles.U m < (cover.card:ℝ) := by
  classical
  have P_A := prod_two_pivots (fun k => (B k \ A).card) i j hij (m+1) aS
  have P_D := prod_two_pivots (fun k => (B k \ D).card) i j hij (m+1) dS
  have P_0 := prod_two_pivots (fun k => (neutralBlocks B A D k).card) i j hij m rS
  rw [ai,aj,hn,show m+2-2=m by omega,Nat.mul_assoc,←pow_succ'] at P_A
  rw [di,dj,hn,show m+2-2=m by omega,Nat.mul_comm (m+1) (m+2),Nat.mul_assoc,←pow_succ'] at P_D
  rw [ri,rj,hn,show m+2-2=m by omega,←pow_two] at P_0
  have hF := count_bothChoices B A D bd
  change _ = _ + ∏ k,(neutralBlocks B A D k).card at hF
  rw [P_A,P_D,P_0] at hF
  simp only [bs,prod_const,card_univ,hn] at hF
  have hFR := congrArg (fun n : ℕ => (n:ℝ)) hF
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hFR
  have h1A := count_oneATargets B A D bd
  change _ + _ * (∏ k,(neutralBlocks B A D k).card) = _ at h1A
  simp only [eA,card_singleton,one_mul,P_A,P_0] at h1A
  have h1D := count_oneATargets B D A bd
  rw [union_comm D A] at h1D
  change _ + _ * (∏ k,(neutralBlocks B A D k).card) = _ at h1D
  simp only [eD,card_singleton,one_mul,P_D,P_0] at h1D
  have h1AR := congrArg (fun n : ℕ => (n:ℝ)) h1A
  have h1DR := congrArg (fun n : ℕ => (n:ℝ)) h1D
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h1AR h1DR
  have h2 := twoExternal_card B A D bd hAD
  simp only [eA,eD,card_singleton,one_mul,P_0] at h2
  have h2R : ((twoExternal B A D).card:ℝ) = ((m:ℝ)+1)^2*(m:ℝ)^m := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using congrArg (fun n : ℕ => (n:ℝ)) h2
  have hdb := strict_doubled_count B A D i j m 0 (m+1) (by omega) bd hAD hij hn ri rj rS z0
    (by rw [z1,Nat.mul_zero]) h1
  simp only [zero_add,←pow_two] at hdb
  have hdbR : ((allDoubled B A D).card:ℝ) = ((m:ℝ)+1)^2*(m:ℝ)^m := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using congrArg (fun n : ℕ => (n:ℝ)) hdb
  have mass := crossed_mass_from_counts B A D m bd hAD (by linarith) (by linarith) h2R hdbR
  apply strict_profile_bound B A D m bd hAD hs hn (fun k => (bs k).le)
    _ ha hd (Or.inr ⟨a,d,eA,eD⟩) _ (XILONAI.SpecialProfiles.crossed_margin_pos m (by omega))
    mass cover hcard hcover
  intro k
  by_cases hki : k=i
  · simp [hki,ri]
  by_cases hkj : k=j
  · simp [hkj,rj]
  · simp [rS k hki hkj]

/-- The (01,21) profile has a positive gap from its local incidence
    sizes. Interchanging the names of the centers gives its mirror. -/
theorem doubled_cover_from_incidence (B : ι → Finset α) (A D : Finset α)
    (i j : ι) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hij : i≠j) (hs : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (eA : exteriorPalette B A = ∅) (eD : exteriorPalette B D = ∅)
    (bs : ∀ k, (B k).card = m+2)
    (ai : (B i \ A).card = m+2) (aj : (B j \ A).card = m)
    (aS : ∀ k, k≠i → k≠j → (B k \ A).card = m+1)
    (dS : ∀ k, (B k \ D).card = m+1)
    (ri : (neutralBlocks B A D i).card = m+1)
    (rj : (neutralBlocks B A D j).card = m-1)
    (rS : ∀ k, k≠i → k≠j → (neutralBlocks B A D k).card = m)
    (z0 : (B i ∩ A).card = 0)
    (z1 : (B j ∩ A).card*(B j ∩ D).card = 2)
    (h1 : ∀ k, k≠i → k≠j → (B k ∩ A).card*(B k ∩ D).card = 1)
    (ha : ∀ k, (B k ∩ A).card ≤ 2) (hd : ∀ k, (B k ∩ D).card ≤ 2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) :
    XILONAI.SpecialProfiles.U m + (((m:ℝ)+1)^m-2*(m:ℝ)^m) ≤ (cover.card:ℝ) ∧
      XILONAI.SpecialProfiles.U m < (cover.card:ℝ) := by
  classical
  have P_A := prod_two_pivots (fun k => (B k \ A).card) i j hij (m+1) aS
  have P_0 := prod_two_pivots (fun k => (neutralBlocks B A D k).card) i j hij m rS
  rw [ai,aj,hn,show m+2-2=m by omega] at P_A
  rw [ri,rj,hn,show m+2-2=m by omega] at P_0
  have hF := count_bothChoices B A D bd
  change _ = _ + ∏ k,(neutralBlocks B A D k).card at hF
  rw [P_A,P_0] at hF
  simp only [bs,dS,prod_const,card_univ,hn] at hF
  have hFR := congrArg (fun n : ℕ => (n:ℝ)) hF
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub (show 1≤m by omega)] at hFR
  have hA : oneATargets B A D = ∅ := by simp [oneATargets,eA]
  have hD : oneATargets B D A = ∅ := by simp [oneATargets,eD]
  have h2 : twoExternal B A D = ∅ := by simp [twoExternal,pairImages,eA]
  have hdb := strict_doubled_count B A D i j m 2 (m-1) (by omega) bd hAD hij hn ri rj rS z0 z1 h1
  rw [show 2+(m-1)=m+1 by omega,←pow_two] at hdb
  have hdbR : ((allDoubled B A D).card:ℝ) = ((m:ℝ)+1)^2*(m:ℝ)^m := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using congrArg (fun n : ℕ => (n:ℝ)) hdb
  have mass := doubled_mass_from_counts B A D m bd hAD (by linarith) hA hD h2 hdbR
  apply strict_profile_bound B A D m bd hAD hs hn (fun k => (bs k).le)
    _ ha hd (Or.inl ⟨eA,eD⟩) _ (XILONAI.SpecialProfiles.doubled_margin_pos m (by omega))
    mass cover hcard hcover
  intro k
  by_cases hki : k=i
  · simp [hki,ri]
  by_cases hkj : k=j
  · rw [hkj,rj]
    omega
  · simp [rS k hki hkj]

/-- The mirrored incidence signature uses the same cover, with
    no change to lists or cardinalities. -/
theorem cover_swap_centers (B : ι → Finset α) (A D : Finset α) (cover : Finset (Finset α)) :
    (∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) ↔
    (∀ T, MinHit (Lists B D A) T → ∃ R ∈ cover, R ⊆ T) :=
  ⟨fun h T ht => h T (minimal_swap_centers B D A T ht),
   fun h T ht => h T (minimal_swap_centers B A D T ht)⟩

#print axioms prod_two_pivots
#print axioms strict_doubled_count
#print axioms crossed_cover_from_incidence
#print axioms doubled_cover_from_incidence
#print axioms cover_swap_centers
end XILONAI.Transversals
