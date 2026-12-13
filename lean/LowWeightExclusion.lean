import WeightBridge

namespace XILONAI.LowCollision
open Finset XilonOverlap XilonDispersed XilonGrid
variable {ι : Type*} [DecidableEq ι]

theorem weight_swap_centers (I : Finset ι) (x y g : ι → ℝ) (a b j : ℝ) :
    weight I x y g a b j = weight I y x g b a j := by
  have hp (J : Finset ι) : P0 J x y g = P0 J y x g := by
    refine prod_congr rfl fun i _ => ?_
    unfold rho
    ring
  have he : E I x y g = E I y x g := by
    refine sum_congr rfl fun i _ => ?_
    rw [hp]
    unfold pair
    ring
  rw [weight,weight,tail,tail,hp,he]
  unfold C
  ring

theorem low_weight_or_special_ordered (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hc : I.card=s) (hu : d+∑ i ∈ I,u i=s) (hv : e+∑ i ∈ I,v i=s)
    (hH : energy I u v d e≤3) (he : e≤d) (hs : 18≤s) :
    let S : ℝ := s
    (d,e,sorted (irregularRows I u v)) ∈ special ∨
    (normalizedCanonical s : ℝ) <
      weight I (fun i => (u i:ℝ)/S) (fun i => (v i:ℝ)/S) (fun _ => 0)
        (1-d/S) (1-e/S) 0 := by
  intro S
  let R := I.filter fun i => (u i,v i) ≠ (1,1)
  have hR : R.card≤8 := XilonLow.at_most_eight I u v d e s hc hu hv hH
  have hQ : (I.filter fun i => (u i,v i) = (1,1)).Nonempty := by
    apply Finset.card_pos.mp
    have H := Finset.card_filter_add_card_filter_not (s := I)
      (p := fun i => (u i,v i) ≠ (1,1))
    simp only [not_not] at H
    change R.card + (I.filter fun i => (u i,v i)=(1,1)).card = I.card at H
    omega
  have hh := weight_gap_exact I u v d e s hc (by omega) hQ
  rcases geometric_canonical_gap I u v d e s hc hu hv hH he hs with h | h
  · exact Or.inl h
  · refine Or.inr (sub_pos.mp ?_)
    rw [hh]
    exact h

theorem low_weight_or_special (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hc : I.card=s) (hu : d+∑ i ∈ I,u i=s) (hv : e+∑ i ∈ I,v i=s)
    (hH : energy I u v d e≤3) (hs : 18≤s) :
    let S : ℝ := s
    (if e≤d then (d,e,sorted (irregularRows I u v))
      else (e,d,sorted (irregularRows I v u))) ∈ special ∨
    (normalizedCanonical s : ℝ) <
      weight I (fun i => (u i:ℝ)/S) (fun i => (v i:ℝ)/S) (fun _ => 0)
        (1-d/S) (1-e/S) 0 := by
  intro S
  by_cases h : e≤d
  · simpa only [if_pos h] using low_weight_or_special_ordered I u v d e s hc hu hv hH h hs
  · have H : energy I v u e d≤3 := by unfold energy at *; linarith only [hH]
    rw [if_neg h, weight_swap_centers]
    exact low_weight_or_special_ordered I v u e d s hc hv hu H (by omega) hs

#print axioms low_weight_or_special_ordered
#print axioms low_weight_or_special
end XILONAI.LowCollision
