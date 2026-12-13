import TriangleFormula
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

theorem center_mass_partition (B : ι → Finset α) (A : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    (A \ palette B).card + ∑ i, (B i∩A).card = A.card := by
  classical
  have E : palette B∩A = (univ : Finset ι).biUnion (fun i => B i∩A) := by
    ext x
    simp only [mem_inter,mem_biUnion,mem_univ,true_and,mem_palette]
    constructor
    · rintro ⟨⟨i,hi⟩,ha⟩
      exact ⟨i,hi,ha⟩
    · rintro ⟨i,hi,ha⟩
      exact ⟨⟨i,hi⟩,ha⟩
  have H := card_sdiff_add_card_inter A (palette B)
  rw [inter_comm A (palette B),E,card_biUnion] at H
  · exact H
  · exact fun i _ j _ hij => (hB hij).mono inter_subset_left inter_subset_left

theorem center_normalized_mass (B : ι → Finset α) (A : Finset α) (s : ℕ)
    (hs : 0<s) (asize : A.card=s) (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    (∑ i, ((B i∩A).card:ℝ)/s)=1-((A \ palette B).card:ℝ)/s := by
  have H := center_mass_partition B A hB
  have K : ((A \ palette B).card:ℝ)+((∑ i,(B i∩A).card : ℕ):ℝ)=s := by
    rw [asize] at H
    exact_mod_cast H
  have Hs : (s:ℝ)≠0 := by positivity
  simp only [div_eq_mul_inv,←Finset.sum_mul,←Nat.cast_sum]
  field_simp
  linarith

theorem weight_centered_exp_lower (B : ι → Finset α) (D : κ → Finset α) (A : Finset α)
    (s : ℕ) (hs : 0<s)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (bs : ∀ i,(B i).card=s) (asize : A.card=s)
    (hvw : combinatorialWeight s (coreWithCenter D (A \ palette B))≤combinatorialWeight s D) :
    let w := combinatorialWeight s D
    let v := combinatorialWeight s (coreWithCenter D (A \ palette B))
    let z := 1-((A \ palette B).card:ℝ)/s
    w+(v-w)*Real.exp (-z) ≤ combinatorialWeight s (centeredFamily B D A) := by
  classical
  intro w v z
  have H := weight_centered_formula B D A s hs hB hBD bs
  change combinatorialWeight s (centeredFamily B D A) =
      w+(v-w)*(∏ i,(1-((B i∩A).card:ℝ)/s)) at H
  rw [H]
  apply type_T_exponential_lower w v _ z hvw
  have J := miss_leaf_product univ (fun i => ((B i∩A).card:ℝ)/s)
    (fun i _ => ⟨by positivity,by
      have K : (B i∩A).card≤s := (card_le_card inter_subset_left).trans_eq (bs i)
      exact (div_le_iff₀ (by positivity : 0<(s:ℝ))).2
        (by simpa using (show ((B i∩A).card:ℝ)≤s by exact_mod_cast K))⟩)
  rwa [center_normalized_mass B A s hs asize hB] at J

/-- After obtaining the lower bound for the reduced four-list core,
the full covering bound follows without enumerating its leaves. -/
theorem type_T_cover_from_core (B : ι → Finset α) (D : κ → Finset α) (A : Finset α)
    (s : ℕ) (hs : 9≤s)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (bs : ∀ i,(B i).card=s) (asize : A.card=s) (ds : ∀ i,(D i).card≤s)
    (hvw : combinatorialWeight s (coreWithCenter D (A \ palette B))≤combinatorialWeight s D)
    (hcore : let w := combinatorialWeight s D
             let v := combinatorialWeight s (coreWithCenter D (A \ palette B))
             let z := 1-((A \ palette B).card:ℝ)/s
             (11/16)*(1-Real.exp (-1)) ≤ w+(v-w)*Real.exp (-z))
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (centeredFamily B D A) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  have H := weight_centered_exp_lower B D A s (by omega) hB hBD bs asize hvw
  have upper := weighted_completion (centeredFamily B D A) s (by omega)
    (by rintro (i|(i|u)); exact (bs i).le; exact ds i; exact asize.le) C hc hcover
  exact XILONAI.TSBridge.cover_strict_from_weight s _ _ _ (by omega)
    (hcore.trans H) (XILONAI.TSBridge.strict_T_comparison s hs) upper

#print axioms weight_centered_exp_lower
#print axioms type_T_cover_from_core
end XILONAI.WeightedExtension
