import FiniteSInventory
import LeeCaseInterfaces
namespace XILONAI.FiniteS
open Finset BipartiteChoice XILONAI.FiniteT XILONAI.LeeBridge XILONAI.WeightedExtension
set_option autoImplicit false

theorem psi_no_small_terms (x : Finset (Fin 5) → ℝ) (hx : InPr 5 x) :
    Psi (suppS 5) univ x = ∑ P ∈ (terms.map (coverOf decode5)).toFinset, ∏ A∈P,x A := by
  rw [inventory_S_exact]
  unfold Psi
  symm
  apply sum_subset (filter_subset _ _)
  intro P hp hn
  have hc : Covers P univ := (mem_filter.mp hp).2.1
  have hs : P⊆suppS 5 := mem_powerset.mp (mem_filter.mp hp).1
  have hsmall : P.card<3 := by
    by_contra ht
    exact hn (mem_filter.mpr ⟨hp,by omega⟩)
  by_contra hprod
  have pos : ∀ A∈P, 0<x A := by
    intro A hA
    have H := hx.1 A (hs hA)
    have HN : x A≠0 := fun h => hprod (prod_eq_zero hA h)
    exact lt_of_le_of_ne H (Ne.symm HN)
  have := hx.2.2 P (fun Q hQ => ⟨hs hQ,pos Q hQ⟩) hc
  omega

theorem finite_S_scale (s : ℕ) (hs : 5≤s) (z : Array ℕ) (x : Finset (Fin 5) → ℝ)
    (hx : InPr 5 x)
    (hmatch : ∀ t∈terms,∀ k∈t, x (decode5 k)=((z[k]?.getD 0:ℕ):ℝ)/s) :
    Psi (suppS 5) univ x * (s:ℝ)^s = (evalTerms s s z terms:ℝ) := by
  rw [psi_no_small_terms x hx]
  have hN := inventory_nodup
  rw [List.sum_toFinset _ hN.1,List.map_map]
  simp only [Function.comp_def]
  have H (t : List ℕ) (ht : t∈terms) :
      (∏ Q∈coverOf decode5 t,x Q) = (t.map (fun k => ((z[k]?.getD 0 : ℕ):ℝ)/s)).prod := by
    unfold coverOf
    rw [List.prod_toFinset _ (hN.2 t ht),List.map_map]
    congr 1
    exact List.map_congr_left (hmatch t ht)
  rw [List.map_congr_left H,normalized_list _ (by positivity) _ _ _ (fun t ht =>
    (term_length_le_five t ht).trans hs)]
  unfold evalTerms
  simp only [Nat.cast_list_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_list_prod,List.map_map,Function.comp_def]

#print axioms finite_S_scale
end XILONAI.FiniteS
