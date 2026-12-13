import GlobalSource

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XilonOverlap XilonDispersed XILONAI.PositiveSource
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

theorem geometric_positive_general (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hs : 0<s) (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (ha : A.card=s) (hd : D.card=s)
    (hsizes : ∀ i,(B i).card=s) :
    let S : ℝ := s
    let a := 1-(extMass B A:ℝ)/S
    let b := 1-(extMass B D:ℝ)/S
    0<sourceC a b →
    (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤
      weight (Finset.univ : Finset ι)
        (fun i => (inc B A i:ℝ)/S) (fun i => (inc B D i:ℝ)/S)
        (fun i => (inc B (A∩D) i:ℝ)/S) a b ((extMass B (A∩D):ℝ)/S) := by
  intro S a b hc
  have hS : 0<S := by dsimp [S]; exact_mod_cast (show 0<s by omega)
  have ss (T : Finset α) (hT : T.card=s) :
      (∑ i,(inc B T i:ℝ)/S) = 1-(extMass B T:ℝ)/S := by
    have H := center_balance B T bd
    rw [hT] at H
    have H' : (extMass B T:ℝ)+∑ i,(inc B T i:ℝ)=S := by dsimp [S]; exact_mod_cast H
    simp only [div_eq_mul_inv,←Finset.sum_mul]
    field_simp [hS.ne']
    linarith only [H']
  have hi (A' : Finset α) (i : ι) : 0≤(inc B A' i:ℝ)/S ∧ (inc B A' i:ℝ)/S≤1 := by
    refine ⟨div_nonneg (by positivity) hS.le,(div_le_iff₀ hS).2 ?_⟩
    have H : inc B A' i≤s := (card_le_card inter_subset_left).trans_eq (hsizes i)
    dsimp [S]
    norm_num
    exact_mod_cast H
  refine positive_source_general (Finset.univ : Finset ι) _ _ _ a b _
    (fun i _ => hi A i) (fun i _ => hi D i) (ss A ha) (ss D hd)
    (sub_le_self _ (div_nonneg (by positivity) hS.le))
    (sub_le_self _ (div_nonneg (by positivity) hS.le))
    (div_nonneg (by positivity) hS.le) ?_ hc
  intro i _
  refine ⟨?_,?_,?_⟩
  · apply max_le _ (div_nonneg (by positivity) hS.le)
    have H := XILONAI.Transversals.rho_eq_neutral_card B A D s hs i (hsizes i)
    have H' : (0:ℝ)≤((neutralBlocks B A D i).card:ℝ)/S := div_nonneg (by positivity) hS.le
    have H'' : (0:ℝ)≤1-(inc B A i:ℝ)/S-(inc B D i:ℝ)/S+(inc B (A∩D) i:ℝ)/S := by
      rw [XilonOverlap.rho] at H
      rw [H]
      exact H'
    linarith only [H'']
  · apply div_le_div_of_nonneg_right _ hS.le
    exact_mod_cast (show inc B (A∩D) i ≤ inc B A i from card_le_card (fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩))
  · apply div_le_div_of_nonneg_right _ hS.le
    exact_mod_cast (show inc B (A∩D) i ≤ inc B D i from card_le_card (fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).2⟩))

#print axioms geometric_positive_general
end XILONAI.LowCollision
