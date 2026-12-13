import Eq18

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XilonOverlap XilonDispersed XILONAI.WeightedExtension
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- The remaining explicit premise is the positive-source estimate (21). -/
theorem dispersed_after_eq18 (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (hsmall : m+2≤22 → ∀ i, inc B A i + inc B D i ≤ cap (m+2))
    (hlarge : 23≤m+2 → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤517/1000)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    (by
      classical
      exact
        let S : ℝ := (m:ℝ)+2
        let a := 1-(extMass B A:ℝ)/S
        let b := 1-(extMass B D:ℝ)/S
        let W := weight (Finset.univ : Finset ι)
          (fun i => (inc B A i:ℝ)/S) (fun i => (inc B D i:ℝ)/S)
          (fun i => (inc B (A∩D) i:ℝ)/S) a b ((extMass B (A∩D):ℝ)/S)
        (0<sourceC a b → (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
            (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) →
        XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ)) := by
  classical
  intro S a b W hpos
  apply dispersed_lower_from_positive_source B A D m hm hn bd bs ha hd hsmall hlarge cover hcard hcover hpos
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    (eq18_combinatorial B A D (m+2) (by omega) bd bs).symm

#print axioms dispersed_after_eq18
end XILONAI.LowCollision
