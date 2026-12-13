import LowWeightExclusion

namespace XILONAI.LowCollision
open Finset XilonOverlap XilonDispersed XilonGrid
variable {ι : Type*} [DecidableEq ι]

theorem weight_overlap_congr (I : Finset ι) (x y g g' : ι → ℝ)
    (a b j : ℝ) (hg : ∀ i ∈ I,g i=g' i) :
    weight I x y g a b j = weight I x y g' a b j := by
  have hp (J : Finset ι) (hJ : J⊆I) : P0 J x y g = P0 J x y g' := by
    refine prod_congr rfl fun i hi => ?_
    unfold rho
    rw [hg i (hJ hi)]
  have he : E I x y g = E I x y g' := by
    refine sum_congr rfl fun i hi => ?_
    rw [hp _ (erase_subset _ _)]
    unfold pair
    rw [hg i hi]
  unfold weight tail
  rw [hp _ (Subset.rfl),he]

/-- End of the dispersed small-mass reduction for the expression in Eq. (18).
Any configuration at or below the canonical weight is one of the six special
profiles. Source estimates are the same explicit premises as in the deeper
dispersed reduction. -/
theorem dispersed_small_mass_special (I : Finset ι) (u v g : ι → ℕ)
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
        else (e,d,sorted (irregularRows I v u))) ∈ special := by
  intro a b W hzero hpos ht
  obtain ⟨hH,hj,hg,_⟩ := XilonLow.surviving_dispersed_profile I u v g d e j s hs hc hu hv
    hsmall hlarge hgu hgv hzero hpos ht
  refine ⟨hj,hg,?_⟩
  rcases low_weight_or_special I u v d e s hc hu hv hH hs with h | h
  · exact h
  · have hh : W = weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ))
        (fun _ => 0) a b 0 := by
      dsimp [W]
      rw [hj,Nat.cast_zero,zero_div]
      apply weight_overlap_congr
      intro i hi
      rw [hg i hi,Nat.cast_zero,zero_div]
    exact ((not_lt_of_ge (hh ▸ ht)) h).elim

#print axioms dispersed_small_mass_special
end XILONAI.LowCollision
