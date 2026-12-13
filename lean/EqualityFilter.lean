import SmallMassCover

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XilonOverlap XilonDispersed
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

def attainingProfiles : List Case := [(0,0,[]),(1,0,[(0,1)]),(1,1,[(0,0)])]

/-- At the canonical threshold, none of the other three special profiles
can be represented by an actual right-hand cover. -/
theorem special_at_threshold (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 4 ≤ m) (hn : Fintype.card ι=m+2)
    (bs : ∀ j, (B j).card=m+2)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (h : blockProfile B A D ∈ special)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (hsmall : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    blockProfile B A D ∈ attainingProfiles := by
  simp only [special,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h
  · simp [attainingProfiles,h]
  · simp [attainingProfiles,h]
  · simp [attainingProfiles,h]
  · exact (not_lt_of_ge hsmall
      (crossed_from_profile B A D m hm hn bs bd hAD h cover hcard hcover)).elim
  · exact (not_lt_of_ge hsmall
      (doubled_from_profile B A D m hm hn bs bd hAD (.inl h) cover hcard hcover)).elim
  · exact (not_lt_of_ge hsmall
      (doubled_from_profile B A D m hm hn bs bd hAD (.inr h) cover hcard hcover)).elim

theorem dispersed_at_threshold (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (hsmall : m+2≤22 → ∀ i, inc B A i + inc B D i ≤ cap (m+2))
    (hlarge : 23≤m+2 → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤517/1000)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    let S : ℝ := (m:ℝ)+2
    let a := 1-(extMass B A:ℝ)/S
    let b := 1-(extMass B D:ℝ)/S
    let W := weight (Finset.univ : Finset ι)
      (fun i => (inc B A i:ℝ)/S) (fun i => (inc B D i:ℝ)/S)
      (fun i => (inc B (A∩D) i:ℝ)/S) a b ((extMass B (A∩D):ℝ)/S)
    (sourceC a b≤0 → 1/2≤W) →
    (0<sourceC a b → (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) →
    W*S^(m+2) ≤ (cover.card:ℝ) →
    (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m →
    Disjoint A D ∧
      (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  intro S a b W hzero hpos hweight hupper
  obtain ⟨hAD,hs | hs⟩ := dispersed_cover_candidates B A D m hm hn bd bs ha hd
    hsmall hlarge cover hzero hpos hweight hupper
  · exact ⟨hAD,Or.inl (special_at_threshold B A D m (by omega) hn bs bd hAD hs cover hcard hcover hupper)⟩
  · exact ⟨hAD,Or.inr (special_at_threshold B D A m (by omega) hn bs bd hAD.symm hs cover hcard
      ((cover_swap_centers B A D cover).mp hcover) hupper)⟩

#print axioms dispersed_at_threshold

#print axioms special_at_threshold
end XILONAI.LowCollision
