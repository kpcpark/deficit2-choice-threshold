import ModerateRoute

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XILONAI.WeightedExtension XILONAI.PositiveSource XilonOverlap XilonDispersed XilonGrid
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- For dispersed bounds no condition on exterior size is needed. Above
those bounds, both exterior counts must be at most 9s/25. The latter is
the explicit entry condition to the certified medium-mass phase. -/
theorem type_C_medium_cover (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (hcap : ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤3/4)
    (hentry : (∃ i, (m+2≤22 ∧ cap (m+2) < inc B A i+inc B D i) ∨
      (23≤m+2 ∧ (517:ℝ)/1000 < ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2))) →
      ((extMass B A:ℝ)/((m:ℝ)+2)≤9/25 ∧ (extMass B D:ℝ)/((m:ℝ)+2)≤9/25))
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  by_cases h : ∃ i, (m+2≤22 ∧ cap (m+2) < inc B A i+inc B D i) ∨
      (23≤m+2 ∧ (517:ℝ)/1000 < ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2))
  · let S : ℝ := ((m+2:ℕ):ℝ)
    let a := 1-(extMass B A:ℝ)/S
    let b := 1-(extMass B D:ℝ)/S
    have hs : 0<S := by positivity
    have cS : S=(m:ℝ)+2 := by simp [S]
    obtain ⟨hea,hed⟩ := hentry h
    rw [←cS] at hea hed
    have hsum (T : Finset α) (hT : T.card=m+2) :
        (∑ i,(inc B T i:ℝ)/S) = 1-(extMass B T:ℝ)/S := by
      have H := center_balance B T bd
      rw [hT] at H
      have H' : (extMass B T:ℝ)+∑ i,(inc B T i:ℝ)=S := by dsimp [S]; exact_mod_cast H
      simp only [div_eq_mul_inv,←Finset.sum_mul]
      field_simp [hs.ne']
      linarith only [H']
    have hgt := moderate_natural_route (Finset.univ : Finset ι)
      (inc B A) (inc B D) (inc B (A∩D)) (m+2) a b ((extMass B (A∩D):ℝ)/S) hm
      (by dsimp [a]; linarith only [hea]) (sub_le_self _ (div_nonneg (by positivity) hs.le))
      (by dsimp [b]; linarith only [hed]) (sub_le_self _ (div_nonneg (by positivity) hs.le))
      (hsum A ha) (hsum D hd) (div_nonneg (by positivity) hs.le)
      (fun i _ => card_le_card (fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩))
      (fun i _ => card_le_card (fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).2⟩))
      (fun i _ => by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap i)
      (by simpa only [Nat.cast_add,Nat.cast_ofNat,mem_univ,true_and] using h)
    have hLists (i : Sum ι Bool) : ((Lists B A D) i).card≤m+2 := by
      rcases i with i | i
      · exact (bs i).le
      · cases i
        · exact ha.le
        · exact hd.le
    have H := weighted_completion (Lists B A D) (m+2) (by omega) hLists cover
      (by simpa only [hn] using hcard) hcover
    rw [eq18_combinatorial B A D (m+2) (by omega) bd bs] at H
    rw [U_eq_normalized_mul m (by omega),←cS]
    exact (mul_le_mul_of_nonneg_right hgt.le (pow_nonneg hs.le _)).trans H
  · have hsmall : m+2≤22 → ∀ i, inc B A i+inc B D i≤cap (m+2) := by
      intro hh i
      by_contra! hh'
      exact h ⟨i,.inl ⟨hh,hh'⟩⟩
    have hlarge : 23≤m+2 → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤517/1000 := by
      intro hh i
      by_contra! hh'
      exact h ⟨i,.inr ⟨hh,hh'⟩⟩
    exact dispersed_type_C_cover B A D m hm hn bd bs ha hd hsmall hlarge cover hcard hcover

#print axioms type_C_medium_cover
end XILONAI.LowCollision
