import FiniteGeometry
import FiniteReplay

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals XILONAI.WeightedExtension
set_option linter.unusedSectionVars false
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

def proj (r : Row) : XILONAI.LowCollision.Row := (r.u,r.v)
def keep (r : Row) : Bool := decide (r.u≠1 ∨ r.v≠1)

theorem row_sorted_to_profile (B : ι → Finset α) (A D : Finset α) :
    ((sortRows (geoRows B A D)).filter keep).map proj =
      sorted (irregularRows univ (inc B A) (inc B D)) := by
  classical
  let I : Finset ι := univ
  let J := I.filter fun i => (inc B A i, inc B D i) ≠ (1,1)
  let f := geoRow B A D
  have hh (i : ι) : keep (f i)=decide ((inc B A i,inc B D i)≠(1,1)) := by
    simp [keep,f,geoRow]
  have hJ : (I.toList.filter (fun i => keep (f i))).Perm J.toList := by
    apply (List.perm_ext_iff_of_nodup (I.nodup_toList.filter _) J.nodup_toList).mpr
    intro i
    simp [J,hh]
    tauto
  apply List.Perm.eq_of_pairwise (le := XILONAI.LowCollision.rowLE)
  · rintro ⟨a,b⟩ ⟨c,d⟩ _ _ h k
    unfold XILONAI.LowCollision.rowLE at h k
    simp only at h k
    have e₁ : a=c := by omega
    have e₂ : b=d := by omega
    subst c; subst d; rfl
  · rw [List.pairwise_map]
    exact (((sort_pairwise (geoRows B A D)).filter keep).imp
      (by intro a b h; unfold rowLE at h; unfold XILONAI.LowCollision.rowLE proj; omega))
  · exact sorted_pairwise _
  · refine (((sort_perm (geoRows B A D)).filter keep).map proj).trans ?_
    unfold geoRows
    change (((I.toList.map f).filter keep).map proj).Perm _
    rw [List.filter_map, List.map_map]
    exact (hJ.map fun i => (inc B A i, inc B D i)).trans (sorted_perm _).symm

theorem exception_geometry (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (ha : A.card=s) (hd : D.card=s)
    (h : exceptions s (extMass B (A∩D)) (sortRows (geoRows B A D))=true) :
    Disjoint A D ∧ blockProfile B A D ∈ special := by
  classical
  have hC := center_balance B A bd
  have hD := center_balance B D bd
  rw [ha,←geo_U B A D] at hC
  rw [hd,←geo_V B A D] at hD
  simp only [exceptions,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨he,hg⟩,hp⟩ := h
  constructor
  · refine centers_disjoint_of_no_share B A D he fun i => ?_
    have hi : geoRow B A D i ∈ geoRows B A D := by simp [geoRows]
    have K := hg _ ((sort_perm _).symm.subset hi)
    simpa [geoRow] using K
  · have H := List.contains_iff_mem.mp hp
    change (s-U (sortRows (geoRows B A D)),s-V (sortRows (geoRows B A D)),
      ((sortRows (geoRows B A D)).filter keep).map proj) ∈ special at H
    rw [row_sorted_to_profile,U_perm (sort_perm _),V_perm (sort_perm _),
      show s-U (geoRows B A D)=extMass B A by omega,
      show s-V (geoRows B A D)=extMass B D by omega] at H
    exact H

theorem type_C_cover_reduction (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 4≤m) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (hfilter : ∀ j : ℕ, ∀ l : List Row, l.length=m+2 →
      (∀ r∈l,r.Valid (m+2)) → U l≤m+2 → V l≤m+2 → j≤m+2-max (U l) (V l) →
      (XilonGrid.normalizedCanonical (m+2):ℝ) < weightsOfMoments (m+2) j l ∨
        exceptions (m+2) j (sortRows (orient l))=true) :
    XILONAI.SpecialProfiles.U m < (cover.card:ℝ) ∨
      Disjoint A D ∧ (blockProfile B A D ∈ special ∨ blockProfile B D A ∈ special) := by
  classical
  let s := m+2
  let l := geoRows B A D
  let j := extMass B (A∩D)
  obtain ⟨hL,hR,hU,hV,hJ⟩ := geo_feasible B A D s hn bs bd ha hd
  rcases hfilter j l hL hR hU hV hJ with H | H
  · rw [←geometry_weight B A D s (by dsimp [s]; omega) bs bd ha hd] at H
    have hF (i : Sum ι Bool) : ((Lists B A D) i).card ≤ s := by
      rcases i with i | i
      · exact (bs i).le
      · cases i
        · exact ha.le
        · exact hd.le
    have K := weighted_completion (Lists B A D) s (by dsimp [s]; omega) hF cover
      (by simpa only [hn] using hcard) hcover
    left
    rw [U_eq_normalized_mul m hm]
    have S : (s:ℝ)=(m:ℝ)+2 := by simp [s]
    rw [←S]
    exact (mul_lt_mul_of_pos_right H (by positivity)).trans_le K
  · by_cases order : U l≤V l
    · have h := exception_geometry B A D s bd ha hd (by simpa [orient,order,l,j] using H)
      exact Or.inr ⟨h.1,Or.inl h.2⟩
    · have swap : l.map Row.swap=geoRows B D A := by
        simp [l,geoRows,geoRow,Row.swap,List.map_map,Function.comp_def,inter_comm A D]
      have h := exception_geometry B D A s bd hd ha
        (by simpa only [orient,if_neg order,swap,j,inter_comm A D] using H)
      exact Or.inr ⟨h.1.symm,Or.inr h.2⟩

theorem cover_certificate (s j : ℕ) (l : List Row) (h₆ : 6≤s) (h₁₇ : s≤17)
    (cert : checkTree s s [] (alphabet s)=true)
    (hn : l.length=s) (hr : ∀ x∈l,x.Valid s)
    (hU : U l≤s) (hV : V l≤s) (hJ : j≤s-max (U l) (V l)) :
    (XilonGrid.normalizedCanonical s:ℝ) < weightsOfMoments s j l ∨
      exceptions s j (sortRows (orient l))=true := by
  rcases finite_certificate s j l h₆ h₁₇ hn hr hU hV hJ cert with h | h
  · left
    have H := score_above_implies_weight_above s j l (by omega) _ h
    have hs0 : (s:ℝ)≠0 := by exact_mod_cast (show s≠0 by omega)
    have hp : (s:ℝ)^s ≠ 0 := pow_ne_zero _ hs0
    have K : (limit s:ℝ)/(s:ℝ)^(l.length+2)= (XilonGrid.normalizedCanonical s:ℝ) := by
      rw [hn,pow_add]
      unfold limit XilonGrid.normalizedCanonical
      push_cast
      field_simp [hp,hs0]
    rwa [K] at H
  · exact Or.inr h

theorem type_C_cover_six_to_eight (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : m+2=6 ∨ m+2=7 ∨ m+2=8) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  have H := type_C_cover_reduction B A D m (by omega) hn bd bs ha hd cover hcard hcover
    (fun j l => finite_six_to_eight_mass (m+2) j l hm)
  rcases H with h | ⟨hAD,h | h⟩
  · exact h.le
  · exact special_from_profile B A D m (by omega) hn bs bd hAD h cover hcard hcover
  · exact special_from_profile B D A m (by omega) hn bs bd hAD.symm h cover hcard
      ((cover_swap_centers B A D cover).mp hcover)

#print axioms type_C_cover_reduction
#print axioms cover_certificate
#print axioms type_C_cover_six_to_eight
end XILONAI.FiniteTypeC
