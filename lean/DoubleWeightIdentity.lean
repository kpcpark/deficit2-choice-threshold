import GeometricNonpositive
import OverlapDoubleCount

namespace XILONAI.Transversals
open Finset XILONAI.WeightedExtension XILONAI.LowCollision XilonOverlap
set_option linter.unusedSectionVars false
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

theorem overlap_double_size (B : ι → Finset α) (A D T : Finset α) (i : ι)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hT : T ∈ overlapDoubledAt B A D i) : T.card = Fintype.card ι+1 := by
  classical
  let C (j : {j // j ≠ i}) := B j.1
  have hC : Pairwise fun j k => Disjoint (C j) (C k) := fun j k h => hB (fun e => h (Subtype.ext e))
  unfold overlapDoubledAt at hT
  obtain ⟨x,hx,y,hy,R,hR,rfl⟩ := (mem_pairImages _ _ _ _).mp hT
  obtain ⟨ha,hd⟩ := neutral_base_avoids C A D R hC hR
  have hxy : x≠y := fun e => (mem_sdiff.mp (mem_inter.mp hx).2).2
    (e.symm ▸ (mem_sdiff.mp (mem_inter.mp hy).2).1)
  have nx : x∉R := fun hh => disjoint_left.mp ha hh (mem_sdiff.mp (mem_inter.mp hx).2).1
  have ny : y∉R := fun hh => disjoint_left.mp hd hh (mem_sdiff.mp (mem_inter.mp hy).2).1
  have hn := card_choiceSet (neutralBlocks C A D) (neutral_disj C A D hC) R hR
  rw [card_except] at hn
  rw [card_insert_of_notMem (by simp [hxy,nx]),card_insert_of_notMem ny,hn]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

theorem overlap_double_mass_raw (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    (∑ T ∈ overlapAllDoubled B A D, absoluteWeight s T) =
      ((overlapAllDoubled B A D).card:ℝ)*(1/(s:ℝ))^(Fintype.card ι+1) := by
  classical
  calc
    _ = ∑ _T ∈ overlapAllDoubled B A D,(1/(s:ℝ))^(Fintype.card ι+1) := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hT
      rw [absoluteWeight,overlap_double_size B A D T i hB hi]
    _ = _ := by simp [nsmul_eq_mul]

theorem rho_eq_neutral_card (B : ι → Finset α) (A D : Finset α)
    (s : ℕ) (hs : 0<s) (i : ι) (hsize : (B i).card=s) :
    rho (fun i => (inc B A i:ℝ)/s) (fun i => (inc B D i:ℝ)/s)
      (fun i => (inc B (A∩D) i:ℝ)/s) i = ((neutralBlocks B A D i).card:ℝ)/s := by
  have H := card_sdiff_add_card_inter (B i) (A∪D)
  have hI : ((B i ∩ A) ∩ (B i ∩ D)) = B i ∩ (A ∩ D) := by
    ext z
    simp only [mem_inter]
    tauto
  have J := card_inter_add_card_union (B i ∩ A) (B i ∩ D)
  rw [hI,←inter_union_distrib_left] at J
  rw [hsize] at H
  have H' : ((neutralBlocks B A D i).card:ℝ)+((B i ∩ (A∪D)).card:ℝ)=s := by
    unfold neutralBlocks
    exact_mod_cast H
  have J' : (inc B (A∩D) i:ℝ)+((B i ∩ (A∪D)).card:ℝ) =
      (inc B A i:ℝ)+(inc B D i:ℝ) := by
    unfold inc
    exact_mod_cast J
  have hs₀ : (s:ℝ)≠0 := by positivity
  unfold rho
  field_simp [hs₀]
  linarith only [H',J']

private theorem exclusive_card (B : ι → Finset α) (A D : Finset α) (i : ι) :
    (((B i) ∩ (A \ D)).card:ℝ) = (inc B A i:ℝ) - inc B (A∩D) i := by
  have hs : B i ∩ (A \ D) = (B i ∩ A) \ (B i ∩ (A∩D)) := by
    ext z
    simp only [mem_sdiff,mem_inter]
    tauto
  have he : B i ∩ (A∩D) ⊆ B i ∩ A := fun z hz =>
    mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩
  have H := card_sdiff_add_card_eq_card he
  rw [←hs] at H
  have H' : (((B i) ∩ (A \ D)).card:ℝ)+(inc B (A∩D) i:ℝ) = inc B A i := by
    unfold inc
    exact_mod_cast H
  linarith

theorem overlap_double_mass_eq_E (B : ι → Finset α) (A D : Finset α)
    (s : ℕ) (hs : 0<s) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hsize : ∀ i, (B i).card=s) :
    (∑ T ∈ overlapAllDoubled B A D, absoluteWeight s T) =
      (by
        classical
        exact E (Finset.univ : Finset ι) (fun i => (inc B A i:ℝ)/s) (fun i => (inc B D i:ℝ)/s)
          (fun i => (inc B (A∩D) i:ℝ)/s)) := by
  classical
  rw [overlap_double_mass_raw B A D s hB,overlapAllDoubled_card B A D hB]
  push_cast
  rw [Finset.sum_mul]
  unfold E
  apply sum_congr rfl
  intro i hi
  let r (j : ι) : ℝ := ((neutralBlocks B A D j).card:ℝ)
  let k := Fintype.card ι
  have hs₀ : (s:ℝ)≠0 := by positivity
  have hprod : P0 (Finset.univ.erase i) (fun i => (inc B A i:ℝ)/s)
      (fun i => (inc B D i:ℝ)/s) (fun i => (inc B (A∩D) i:ℝ)/s) =
      (∏ j : {j // j≠i}, r j.1)/(s:ℝ)^(k-1) := by
    unfold P0
    simp only [rho_eq_neutral_card B A D s hs _ (hsize _)]
    rw [prod_div_distrib,prod_const,card_erase_of_mem hi,card_univ]
    congr 1
    rw [←Finset.prod_subtype (Finset.univ.erase i) (fun j => by simp) r]
  rw [hprod,exclusive_card B A D i,exclusive_card B D A i,inter_comm D A]
  have hk : 0<k := Fintype.card_pos_iff.mpr ⟨i⟩
  have hp : k+1 = (k-1)+2 := by omega
  unfold pair
  change _ * (1/(s:ℝ))^(k+1) = _
  rw [hp,pow_add,div_pow,div_pow]
  field_simp [hs₀]
  dsimp [r]
  ring

#print axioms overlap_double_mass_eq_E
end XILONAI.Transversals
