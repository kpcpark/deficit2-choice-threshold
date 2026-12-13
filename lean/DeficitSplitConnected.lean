import DeficitTwoStar
namespace XILONAI.DeficitOne
open Finset BipartiteChoice XilonGrid XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem component_shape_bound {r s : ℕ} (hs : 1≤s) (F : Fin r → Finset α)
    (hu : IsUniform s F) (hc : (intersectionGraph F).Connected) (hd : deficit F=1) :
    2≤r ∧ (sigma (r-1)≤hittingWeight s F ∨ (11/16:ℝ)≤hittingWeight s F) := by
  have hn := isUniform_allNonempty hs hu
  have hr : 2≤r := by
    by_contra ht
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact hc.nonempty.elim fun i => i.elim0
    · obtain ⟨T,hT,hcard⟩ := exists_min_hittingSet hn
      have hle := card_le_of_mem_minimalHittingSets hT
      have hpos : 1≤T.card := by
        obtain ⟨c,hc⟩ := (mem_minimalHittingSets.mp hT).1.2 0
        exact card_pos.mpr ⟨c,(mem_inter.mp hc).1⟩
      unfold deficit at hd
      omega
  have hm : ¬ HasMatching (intersectionGraph F) 2 := fun h => by
    have H := matching_le_deficit hn h
    omega
  refine ⟨hr,?_⟩
  rcases connected_nu_le_one_star_or_triangle hr _ hc hm with ⟨c,hc'⟩|rfl
  · exact Or.inl (star_weight_ge_sigma hs F hu c hc')
  · apply Or.inr
    apply triangle_family_weight_ge_eleven_sixteenths hs F hu
    by_contra h3
    exact no_triple_color_of_deficit_one hn hd.le
      (by decide) (by decide) (by decide) (nonempty_iff_ne_empty.mpr h3)

theorem triangle_star_strict (s a : ℕ) (hs : 6≤s) (ha : 1≤a) (has : a≤s) :
    (normalizedCanonical s:ℝ) < (11/16:ℝ)*sigma a := by
  by_cases h : s<9
  · have R := (Rat.cast_lt (K:=ℝ)).2
      (finite_triangle_star_table ⟨s,h⟩ ⟨a,by omega⟩ hs ha has)
    push_cast [sigmaQ] at R
    exact R
  · have H := XILONAI.TSBridge.strict_T_comparison s (by omega)
    have hσ := sigma_finite_correction a ha
    have hp : pConst ≤ sigma a := le_trans (le_add_of_nonneg_right (by positivity)) hσ
    exact H.trans_le (mul_le_mul_of_nonneg_left hp (by norm_num))

theorem triangle_triangle_strict (s : ℕ) (hs : 6≤s) :
    (normalizedCanonical s:ℝ) < (11/16:ℝ)^2 := by
  by_cases h : s<9
  · have H : ∀ (i : Fin 9), 6 ≤ i.val → normalizedCanonical i.val < (11/16:ℚ)^2 := by decide +kernel
    have R := (Rat.cast_lt (K:=ℝ)).2 (H ⟨s,h⟩ hs)
    norm_num at R ⊢
    exact R
  · exact (XILONAI.TSBridge.strict_T_comparison s (by omega)).trans_le
      (by have H := pConst_lt_eleven_sixteenths.le; change 1-Real.exp (-1)≤_ at H; nlinarith)

theorem split_connected_deficit_one_weight {r₁ r₂ s : ℕ} (F : Fin r₁ → Finset α) (G : Fin r₂ → Finset α)
    (hs : 6≤s) (hsize : r₁+r₂≤s+2)
    (hf : IsUniform s F) (hg : IsUniform s G)
    (cf : (intersectionGraph F).Connected) (cg : (intersectionGraph G).Connected)
    (df : deficit F=1) (dg : deficit G=1) :
    (normalizedCanonical s:ℝ) < hittingWeight s F*hittingWeight s G := by
  obtain ⟨rf,bf⟩ := component_shape_bound (by omega) F hf cf df
  obtain ⟨rg,bg⟩ := component_shape_bound (by omega) G hg cg dg
  have pos_sigma (a : ℕ) (ha : 1≤a) : 0≤sigma a :=
    (add_nonneg pConst_pos.le (by positivity)).trans (sigma_finite_correction a ha)
  rcases bf with hf'|hf' <;> rcases bg with hg'|hg'
  · exact (two_star_strict s (r₁-1) (r₂-1) hs (by omega) (by omega) (by omega)).trans_le
      (mul_le_mul hf' hg' (pos_sigma _ (by omega)) ((pos_sigma _ (by omega)).trans hf'))
  · have H := triangle_star_strict s (r₁-1) hs (by omega) (by omega)
    rw [mul_comm] at H
    exact H.trans_le (mul_le_mul hf' hg' (by norm_num) ((pos_sigma _ (by omega)).trans hf'))
  · exact (triangle_star_strict s (r₂-1) hs (by omega) (by omega)).trans_le
      (mul_le_mul hf' hg' (pos_sigma _ (by omega)) ((by norm_num : (0:ℝ)≤11/16).trans hf'))
  · apply (triangle_triangle_strict s hs).trans_le
    rw [pow_two]
    exact mul_le_mul hf' hg' (by norm_num) ((by norm_num : (0:ℝ)≤11/16).trans hf')

#print axioms split_connected_deficit_one_weight
end XILONAI.DeficitOne
