import ProfileExhaustive
import DispersedSurvivors
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Cast

namespace XILONAI.LowCollision
open Finset XilonDispersed XilonOverlap XilonGrid

set_option linter.unusedSectionVars false

variable {ι : Type*} [DecidableEq ι]

theorem sum_toList (I : Finset ι) (f : ι → ℕ) :
    (I.toList.map f).sum = ∑ i ∈ I, f i := by
  change _ = (I.val.map f).sum
  rw [← Finset.coe_toList I, Multiset.map_coe, Multiset.sum_coe]

theorem irregular_balance (I : Finset ι) (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) (d s : ℕ) (hc : I.card = s)
    (h : d + ∑ i ∈ I, f i = s) (h1 : ∀ i ∈ I, ¬p i → f i = 1) :
    (∑ i ∈ I with p i, f i) + d = (I.filter p).card := by
  have P := Finset.sum_filter_add_sum_filter_not I p f
  have C := Finset.sum_filter_add_sum_filter_not I p (fun _ => (1:ℕ))
  have U : (∑ i ∈ I with ¬p i, f i) = ∑ i ∈ I with ¬p i, (1:ℕ) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact h1 i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  rw [U] at P
  have C' : (I.filter p).card + (I.filter fun i => ¬p i).card = I.card := by simpa using C
  have P' : (∑ i ∈ I with p i, f i) + (I.filter fun i => ¬p i).card = ∑ i ∈ I, f i := by simpa using P
  omega

theorem c2_eq_choose (n : ℕ) : c2 n = n.choose 2 := (Nat.choose_two_right n).symm

theorem energy_cast (I : Finset ι) (u v : ι → ℕ) (d e : ℕ) :
    energy I u v d e =
      ((c2 d + c2 e + ∑ i ∈ I, rowCost (u i,v i) : ℕ):ℝ) := by
  unfold energy rowCost pairs
  simp only [Finset.sum_add_distrib, c2_eq_choose]
  push_cast
  simp only [Nat.cast_choose_two]
  ring

noncomputable def irregularRows (I : Finset ι) (u v : ι → ℕ) : List Row :=
  ((I.filter fun i => (u i,v i) ≠ (1,1)).toList.map fun i => (u i,v i))

theorem geometric_inventory (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hc : I.card = s) (hu : d + ∑ i ∈ I, u i = s) (hv : e + ∑ i ∈ I, v i = s)
    (hH : energy I u v d e ≤ 3) (he : e ≤ d) :
    (d,e,sorted (irregularRows I u v)) ∈ allCases := by
  let p := fun i => (u i,v i) ≠ (1,1)
  have hc' : (irregularRows I u v).length = (I.filter p).card := by
    simp [irregularRows, p]
  apply complete_inventory
  · rw [hc']
    exact XilonLow.at_most_eight I u v d e s hc hu hv hH
  · rw [hc', rowSum, irregularRows, List.map_map, sum_toList]
    exact irregular_balance I p u d s hc hu (fun i _ h => congrArg Prod.fst (not_not.mp h))
  · rw [hc', rowSum, irregularRows, List.map_map, sum_toList]
    exact irregular_balance I p v e s hc hv (fun i _ h => congrArg Prod.snd (not_not.mp h))
  · exact he
  · rw [energy_cast] at hH
    have H : c2 d + c2 e + ∑ i ∈ I, rowCost (u i,v i) ≤ 3 := by exact_mod_cast hH
    rw [rowEnergy, irregularRows, List.map_map, sum_toList]
    change c2 d + c2 e + ∑ i ∈ I with p i, rowCost (u i,v i) ≤ 3
    have Q : ∑ i ∈ I with p i, rowCost (u i,v i) ≤ ∑ i ∈ I, rowCost (u i,v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
    have hU := Finset.single_le_sum (f := fun i => pairs (u i))
      (fun i _ => pairs_nonneg (u i)) hi
    have hV := Finset.single_le_sum (f := fun i => pairs (v i))
      (fun i _ => pairs_nonneg (v i)) hi
    unfold energy at hH
    have hh : pairs (u i) + pairs (v i) ≤ 3 := by
      linarith only [hU,hV,hH,pairs_nonneg d,pairs_nonneg e]
    exact ⟨(XilonLow.pair_count _ _ hh).1,(XilonLow.pair_count _ _ hh).2.1,hp⟩

theorem geometric_certificate (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hc : I.card = s) (hu : d + ∑ i ∈ I, u i = s) (hv : e + ∑ i ∈ I, v i = s)
    (hH : energy I u v d e ≤ 3) (he : e ≤ d) (hs : 18 ≤ s) (F G : ℝ)
    (hG : 0 < G) (hFG : (8/3:ℝ)*G ≤ F)
    (ha : 0 ≤ aScaled s d e (sorted (irregularRows I u v))) :
    let r := sorted (irregularRows I u v)
    (d,e,r) ∈ special ∨ 0 < aScaled s d e r * F + bScaled s d e r * G := by
  intro r
  by_cases hh : (d,e,r) ∈ special
  · exact Or.inl hh
  · exact Or.inr (inventory_certificate_gap s F G (by exact_mod_cast hs)
      (d,e,r) hh (geometric_inventory I u v d e s hc hu hv hH he) ha hG hFG)


/-- For either orientation of the two centers, every surviving dispersed geometry
has zero overlaps and a canonical row profile in the certified inventory. -/
theorem dispersed_inventory (I : Finset ι) (u v g : ι → ℕ)
    (d e j s : ℕ) (hs : 18≤s) (hc : I.card=s)
    (hu : d+∑ k ∈ I,u k=s) (hv : e+∑ k ∈ I,v k=s)
    (hsmall : s≤22 → ∀ k ∈ I,u k+v k≤cap s)
    (hlarge : 23≤s → ∀ k ∈ I,((u k:ℝ)+(v k:ℝ))/(s:ℝ)≤517/1000)
    (hgu : ∀ k ∈ I,g k≤u k) (hgv : ∀ k ∈ I,g k≤v k) :
    let a := 1-(d:ℝ)/(s:ℝ)
    let b := 1-(e:ℝ)/(s:ℝ)
    let W := weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ))
      (fun i => (g i:ℝ)/(s:ℝ)) a b ((j:ℝ)/(s:ℝ))
    (sourceC a b≤0 → 1/2≤W) →
    (0<sourceC a b → (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) →
    W≤(normalizedCanonical s:ℝ) →
    j=0 ∧ (∀ i ∈ I,g i=0) ∧
      (if e≤d then (d,e,sorted (irregularRows I u v))
        else (e,d,sorted (irregularRows I v u))) ∈ allCases := by
  intro a b W hzero hpos ht
  obtain ⟨hH,hj,hg,_⟩ := XilonLow.surviving_dispersed_profile I u v g d e j s hs hc hu hv
    hsmall hlarge hgu hgv hzero hpos ht
  refine ⟨hj,hg,?_⟩
  split_ifs with h
  · exact geometric_inventory I u v d e s hc hu hv hH h
  · have H : energy I v u e d ≤ 3 := by
      unfold energy at *
      linarith only [hH]
    exact geometric_inventory I v u e d s hc hv hu H (by omega)

#print axioms dispersed_inventory

#print axioms geometric_inventory
#print axioms geometric_certificate

end XILONAI.LowCollision
