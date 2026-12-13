import ResidualMass

namespace XILONAI.Transversals
open Finset XILONAI.WeightedExtension XILONAI.LowCollision XilonOverlap
set_option linter.unusedSectionVars false
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

theorem exterior_inter (B : ι → Finset α) (A D : Finset α) :
    exteriorPalette B (A∩D) = exteriorPalette B A ∩ exteriorPalette B D := by
  ext z
  simp only [mem_exteriorPalette,mem_inter]
  tauto

private theorem cast_sdiff_card (P Q : Finset α) :
    ((P\Q).card:ℝ) = (P.card:ℝ)-(P∩Q).card := by
  have H := card_sdiff_add_card_inter P Q
  have H' : ((P\Q).card:ℝ)+((P∩Q).card:ℝ)=P.card := by exact_mod_cast H
  linarith

theorem residual_mass_indicator (B : ι → Finset α) (R A D : Finset α) (s : ℕ) :
    let a := 1-(extMass B A:ℝ)/s
    let b := 1-(extMass B D:ℝ)/s
    let μ := (extMass B (A∩D):ℝ)/s
    (by classical exact
      (∑ T ∈ augmentationUniverse B R A D, absoluteWeight s T) =
        1-(if Disjoint R A then a else 0)-(if Disjoint R D then b else 0)+
        (if Disjoint R (A∪D) then C a b μ else 0)) := by
  classical
  intro a b μ
  by_cases hA : Disjoint R A <;> by_cases hD : Disjoint R D
  · have hh : Disjoint R (A∪D) := disjoint_union_right.mpr ⟨hA,hD⟩
    rw [if_pos hA,if_pos hD,if_pos hh,residual_mass_both B R A D s hA hD]
    dsimp [a,b,μ,extMass]
    rw [exterior_inter B A D,cast_sdiff_card,cast_sdiff_card,inter_comm (exteriorPalette B D)]
    unfold C
    ring
  · have hh : ¬Disjoint R (A∪D) := fun h => hD (disjoint_union_right.mp h).2
    rw [if_pos hA,if_neg hD,if_neg hh,residual_mass_one B R A D s false hA hD]
    dsimp [a,extMass,center]
    ring
  · have hh : ¬Disjoint R (A∪D) := fun h => hA (disjoint_union_right.mp h).1
    rw [if_neg hA,if_pos hD,if_neg hh,residual_mass_one B R A D s true hD hA]
    dsimp [b,extMass,center]
    ring
  · have hh : ¬Disjoint R (A∪D) := fun h => hA (disjoint_union_right.mp h).1
    rw [if_neg hA,if_neg hD,if_neg hh,residual_mass_none B R A D s hA hD]
    ring

private theorem trim_normal (B : ι → Finset α) (A : Finset α) (s : ℕ)
    (hs : 0<s) (i : ι) (hsize : (B i).card=s) :
    ((B i\A).card:ℝ)/s = 1-(inc B A i:ℝ)/s := by
  have H := card_sdiff_add_card_inter (B i) A
  rw [hsize] at H
  have H' : ((B i\A).card:ℝ)+(inc B A i:ℝ)=s := by unfold inc; exact_mod_cast H
  field_simp [show (s:ℝ)≠0 by positivity]
  linarith only [H']

theorem eq18_combinatorial (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hs : 0<s) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hsize : ∀ i, (B i).card=s) :
    combinatorialWeight s (Lists B A D) =
      (by
        classical
        exact weight (Finset.univ : Finset ι) (fun i => (inc B A i:ℝ)/s)
          (fun i => (inc B D i:ℝ)/s) (fun i => (inc B (A∩D) i:ℝ)/s)
          (1-(extMass B A:ℝ)/s) (1-(extMass B D:ℝ)/s) ((extMass B (A∩D):ℝ)/s)) := by
  classical
  let k := (1/(s:ℝ))^Fintype.card ι
  let x := fun i => (inc B A i:ℝ)/s
  let y := fun i => (inc B D i:ℝ)/s
  let g := fun i => (inc B (A∩D) i:ℝ)/s
  let a := 1-(extMass B A:ℝ)/s
  let b := 1-(extMass B D:ℝ)/s
  let μ := (extMass B (A∩D):ℝ)/s
  have kz : k = 1/(s:ℝ)^Fintype.card ι := by simp [k,div_pow]
  have hs₀ : (s:ℝ)≠0 := by positivity
  have all : k*((choiceSets B).card:ℝ)=1 := by
    rw [card_choiceSets B hB]
    simp only [hsize,prod_const,card_univ,Nat.cast_pow,kz]
    field_simp
  have missed (T : Finset α) :
      k*(((choiceSets B).filter (fun R => Disjoint R T)).card:ℝ) =
        ∏ i, ((B i\T).card:ℝ)/s := by
    rw [←choiceSets_avoid B hB T,
      card_choiceSets _ (show Pairwise fun i j => Disjoint (B i\T) (B j\T) from
        fun i j hij => (hB hij).mono sdiff_subset sdiff_subset)]
    rw [prod_div_distrib,prod_const,card_univ,kz,Nat.cast_prod]
    ring
  have Aprod : k*(((choiceSets B).filter (fun R => Disjoint R A)).card:ℝ) = XilonLocal.P univ x := by
    rw [missed]
    exact prod_congr rfl fun i _ => trim_normal B A s hs i (hsize i)
  have Dprod : k*(((choiceSets B).filter (fun R => Disjoint R D)).card:ℝ) = XilonLocal.P univ y := by
    rw [missed]
    exact prod_congr rfl fun i _ => trim_normal B D s hs i (hsize i)
  have Zprod : k*(((choiceSets B).filter (fun R => Disjoint R (A∪D))).card:ℝ) = P0 univ x y g := by
    rw [missed]
    exact prod_congr rfl fun i _ => (rho_eq_neutral_card B A D s hs i (hsize i)).symm
  have I (T : Finset α) (u : ℝ) :
      (∑ R ∈ choiceSets B, if Disjoint R T then u else 0) =
        (((choiceSets B).filter (fun R => Disjoint R T)).card:ℝ)*u := by
    rw [←sum_filter]
    simp [nsmul_eq_mul]
  have mf : (∑ R ∈ choiceSets B, ∑ T ∈ augmentationUniverse B R A D, absoluteWeight s T) =
      ((choiceSets B).card:ℝ) - (((choiceSets B).filter (fun R => Disjoint R A)).card:ℝ)*a -
        (((choiceSets B).filter (fun R => Disjoint R D)).card:ℝ)*b +
        (((choiceSets B).filter (fun R => Disjoint R (A∪D))).card:ℝ)*C a b μ := by
    simp_rw [residual_mass_indicator B _ A D s]
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,I]
    rfl
  rw [eq18_split_exact B A D s hs hB hsize,mf]
  change k*_ + E univ x y g = weight univ x y g a b μ
  unfold weight tail
  nlinarith only [
    all,Aprod,Dprod,Zprod,
    congrArg (fun w : ℝ => w*a) Aprod,
    congrArg (fun w : ℝ => w*b) Dprod,
    congrArg (fun w : ℝ => w*C a b μ) Zprod]

#print axioms eq18_combinatorial
end XILONAI.Transversals
