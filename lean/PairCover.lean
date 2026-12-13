import PairTransfer
namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals XILONAI.WeightedExtension
set_option autoImplicit false
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem normalized_limit (s k : ℕ) (hs : 0<s) :
    (XilonGrid.normalizedCanonical s:ℝ)*(s:ℝ)^(s+k) =
      (s:ℝ)^k*(XILONAI.Energy.canonical s:ℝ) := by
  have H : (s:ℝ)≠0 := by positivity
  unfold XilonGrid.normalizedCanonical
  push_cast
  rw [pow_add]
  field_simp [pow_ne_zero _ H]

theorem type_C_pair_cover (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 12≤m+2) (hm' : m+2≤17) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (allowed : List (List (ℕ×ℕ))) (hp : checkPairs (m+2) allowed=true)
    (hrestore : allowed.all (restoreProfile (m+2))=true) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  by_contra! h
  let s := m+2
  let l := geoRows B A D
  let j := extMass B (A∩D)
  have hs : 0<s := by dsimp [s]; omega
  have hF (i : Sum ι Bool) : ((Lists B A D) i).card ≤ s := by
    rcases i with i | i
    · exact (bs i).le
    · cases i
      · exact ha.le
      · exact hd.le
  have K := weighted_completion (Lists B A D) s hs hF cover
    (by simpa only [hn] using hcard) hcover
  have Hs : 0<(s:ℝ) := by positivity
  have S : (s:ℝ)=(m:ℝ)+2 := by simp [s]
  have hW : combinatorialWeight s (Lists B A D) ≤ (XilonGrid.normalizedCanonical s:ℝ) := by
    have H := K.trans h.le
    rw [U_eq_normalized_mul m (by omega),←S] at H
    exact (mul_le_mul_iff_left₀ (pow_pos Hs _)).mp H
  obtain ⟨hl,hr,hU,hV,hJ⟩ := geo_feasible B A D s hn bs bd ha hd
  obtain ⟨hpair,hmass⟩ := geometry_pair_bound B A D s hs bs bd ha hd hm hm' hW
  have QT : ((pairThreshold s:ℤ):ℝ)=(XilonGrid.normalizedCanonical s:ℝ)*(s:ℝ)^(s+3) := by
    rw [normalized_limit s 3 hs]
    unfold pairThreshold limit
    push_cast
    ring
  have hQ : pairScore s (moment s (l.map (saturate s)))≤pairThreshold s := by
    have J : ((pairScore s (moment s (l.map (saturate s))):ℤ):ℝ)≤(pairThreshold s:ℝ) := by
      rw [QT]
      calc
        _ ≤ (s:ℝ)^((l.map (saturate s)).length+3)*combinatorialWeight s (Lists B A D) := hpair
        _ ≤ _ := by rw [List.length_map,show l.length=s from hl,mul_comm (XilonGrid.normalizedCanonical s:ℝ)]
                    exact mul_le_mul_of_nonneg_left hW (by positivity)
    exact_mod_cast J
  have Q := below_pair_or_restore s j allowed l (by dsimp [s]; omega) hm' hl hr hU hV hJ
    (by simpa only [U_saturate,V_saturate] using hmass) hQ hp hrestore
  rcases Q with hstrict | hexc
  · have H := score_above_implies_weight_above s j l hs _ hstrict
    have G : (limit s:ℝ)/(s:ℝ)^(l.length+2) = (XilonGrid.normalizedCanonical s:ℝ) := by
      apply (div_eq_iff (pow_ne_zero _ Hs.ne')).2
      rw [show l.length=s from hl,normalized_limit s 2 hs]
      unfold limit
      push_cast
      rfl
    rw [G,←geometry_weight B A D s hs bs bd ha hd] at H
    exact (not_lt_of_ge hW) H
  · by_cases order : U l≤V l
    · have hh := exception_geometry B A D s bd ha hd (by simpa [orient,order,l,j] using hexc)
      exact (not_lt_of_ge (special_from_profile B A D m (by omega) hn bs bd hh.1 hh.2 cover hcard hcover)) h
    · have swap : l.map Row.swap=geoRows B D A := by
        simp [l,geoRows,geoRow,Row.swap,List.map_map,Function.comp_def,inter_comm A D]
      have hh := exception_geometry B D A s bd hd ha
        (by simpa only [orient,if_neg order,swap,j,inter_comm A D] using hexc)
      exact (not_lt_of_ge (special_from_profile B D A m (by omega) hn bs bd hh.1 hh.2 cover hcard
        ((cover_swap_centers B A D cover).mp hcover))) h

#print axioms type_C_pair_cover
end XILONAI.FiniteTypeC
