import DeficitSplitConnected
namespace XILONAI.DeficitOne
open Finset BipartiteChoice XilonGrid XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem deficit_one_weight_profile {r s : ℕ} (F : Fin r → Finset α)
    (hs : 1≤s) (hr : 1≤r) (hu : IsUniform s F) (hd : deficit F=1) :
    2≤r ∧ ((∃ a : ℕ,1≤a ∧ a≤r-1 ∧ sigma a≤hittingWeight s F) ∨ (11/16:ℝ)≤hittingWeight s F) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hc : (intersectionGraph F).Connected
    · obtain ⟨hr,H⟩ := component_shape_bound hs F hu hc hd
      exact ⟨hr,H.elim (fun h => Or.inl ⟨r-1,by omega,le_rfl,h⟩) Or.inr⟩
    · obtain ⟨r₁,r₂,e,F₁,F₂,hr₁,hr₂,he,hf,hdis⟩ := split_disconnected hr F hc
      have EQ : F ∘ e = Fin.append F₁ F₂ := funext hf
      have hU₁ : IsUniform s F₁ := fun i => by
        have E := congrFun EQ (Fin.castAdd r₂ i)
        simp [Fin.append_left] at E
        rw [←E]; exact hu _
      have hU₂ : IsUniform s F₂ := fun i => by
        have E := congrFun EQ (Fin.natAdd r₁ i)
        simp [Fin.append_right] at E
        rw [←E]; exact hu _
      have D : deficit F = deficit F₁+deficit F₂ := by
        rw [←deficit_comp_equiv e F,EQ]
        exact deficit_append F₁ F₂ (isUniform_allNonempty hs hU₁) (isUniform_allNonempty hs hU₂) hdis
      have W : hittingWeight s F=hittingWeight s F₁*hittingWeight s F₂ := by
        rw [←hittingWeight_comp_equiv e s F,EQ]
        exact hittingWeight_append s F₁ F₂ hdis
      rw [W]
      refine ⟨by omega,?_⟩
      by_cases h0 : deficit F₁=0
      · rw [deficit_zero_weight_one hs F₁ hU₁ h0,one_mul]
        have H := (ih r₂ (by omega) F₂ hr₂ hU₂ (by omega)).2
        exact H.elim (fun ⟨a,ha,hab,hW⟩ => Or.inl ⟨a,ha,by omega,hW⟩) Or.inr
      · have d2 : deficit F₂=0 := by omega
        rw [deficit_zero_weight_one hs F₂ hU₂ d2,mul_one]
        have H := (ih r₁ (by omega) F₁ hr₁ hU₁ (by omega)).2
        exact H.elim (fun ⟨a,ha,hab,hW⟩ => Or.inl ⟨a,ha,by omega,hW⟩) Or.inr

theorem split_deficit_one_weight {r₁ r₂ s : ℕ} (F : Fin r₁ → Finset α) (G : Fin r₂ → Finset α)
    (hs : 6≤s) (hsize : r₁+r₂≤s+2) (hr₁ : 1≤r₁) (hr₂ : 1≤r₂)
    (hf : IsUniform s F) (hg : IsUniform s G) (df : deficit F=1) (dg : deficit G=1) :
    (normalizedCanonical s:ℝ) < hittingWeight s F*hittingWeight s G := by
  obtain ⟨rf,bf⟩ := deficit_one_weight_profile F (by omega) hr₁ hf df
  obtain ⟨rg,bg⟩ := deficit_one_weight_profile G (by omega) hr₂ hg dg
  have pos_sigma (a : ℕ) (ha : 1≤a) : 0≤sigma a :=
    (add_nonneg pConst_pos.le (by positivity)).trans (sigma_finite_correction a ha)
  rcases bf with ⟨a,ha,ra,hf'⟩|hf' <;> rcases bg with ⟨b,hb,rb,hg'⟩|hg'
  · exact (two_star_strict s a b hs ha hb (by omega)).trans_le
      (mul_le_mul hf' hg' (pos_sigma _ hb) ((pos_sigma _ ha).trans hf'))
  · have H := triangle_star_strict s a hs ha (by omega)
    rw [mul_comm] at H
    exact H.trans_le (mul_le_mul hf' hg' (by norm_num) ((pos_sigma _ ha).trans hf'))
  · exact (triangle_star_strict s b hs hb (by omega)).trans_le
      (mul_le_mul hf' hg' (pos_sigma _ hb) ((by norm_num : (0:ℝ)≤11/16).trans hf'))
  · apply (triangle_triangle_strict s hs).trans_le
    rw [pow_two]
    exact mul_le_mul hf' hg' (by norm_num) ((by norm_num : (0:ℝ)≤11/16).trans hf')

#print axioms deficit_one_weight_profile
#print axioms split_deficit_one_weight
end XILONAI.DeficitOne
