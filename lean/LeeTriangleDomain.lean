import LeeSupportPolynomial
namespace XILONAI.LeeBridge
open Finset XILONAI.Transversals XILONAI.WeightedExtension
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem support_mass_row {r s : ℕ} (F : Fin r → Finset α)
    (allowed : Finset (Finset (Fin r))) (hA : positiveSupports F⊆allowed) (i : Fin r) :
    (∑ Q∈allowed.filter (fun Q => i∈Q),supportMass s F Q)=((F i).card:ℝ)/s := by
  classical
  have E : supportFamily F i⊆allowed.filter (fun Q => i∈Q) := by
    intro Q hQ
    have H := (mem_supportFamily F i Q).mp hQ
    exact mem_filter.mpr ⟨hA H.2,H.1⟩
  have hsum : (∑ Q∈supportFamily F i,supportMass s F Q) =
      ∑ Q∈allowed.filter (fun Q => i∈Q),supportMass s F Q := by
    apply sum_subset E
    intro Q hQ hn
    have E0 : supportClass F Q=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxq := (mem_filter.mp hx).2
      have hi : i∈colorSupport F x := by rw [hxq]; exact (mem_filter.mp hQ).2
      exact hn (mem_image.mpr ⟨x,(mem_colorSupport F x i).1 hi,hxq⟩)
    simp [supportMass,E0]
  rw [←hsum]
  unfold supportMass
  simp only [div_eq_mul_inv,←Finset.sum_mul,←Nat.cast_sum,←row_support_partition]

theorem triple_core_supports_allowed (F : Fin 4 → Finset α)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2)) :
    positiveSupports F⊆BipartiteChoice.suppT := by
  classical
  intro Q hQ
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
  obtain ⟨i,hi⟩ := (mem_palette F).1 hx
  have hn : (colorSupport F x).Nonempty := ⟨i,(mem_colorSupport F x i).2 hi⟩
  have tb : ∀ S : Finset (Fin 4), S.Nonempty →
      (¬ ((0:Fin 4)∈S ∧ (1:Fin 4)∈S ∧ (2:Fin 4)∈S)) →
      S∈BipartiteChoice.suppT := by decide +kernel
  exact tb _ hn (fun h => htri x ⟨(mem_colorSupport F x 0).1 h.1,
    (mem_colorSupport F x 1).1 h.2.1,(mem_colorSupport F x 2).1 h.2.2⟩)

theorem inPT_of_triangle_core {s : ℕ} (F : Fin 4 → Finset α) (hs : 0<s)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2))
    (hFull : ∀ i∈BipartiteChoice.triSet,(F i).card=s) (hShort : (F 3).card≤s) :
    BipartiteChoice.InPT (supportMass s F) := by
  have H := triple_core_supports_allowed F htri
  refine ⟨fun Q hQ => by unfold supportMass; positivity,?_ ,?_⟩
  · intro i hi
    rw [support_mass_row F _ H i,hFull i hi,div_self (by positivity)]
  · rw [support_mass_row F _ H 3]
    exact (div_le_iff₀ (by positivity : 0<(s:ℝ))).2
      (by simpa using (show ((F 3).card:ℝ)≤s by exact_mod_cast hShort))

/-- The weight of the adjoined (four-list) triangle core is exactly
the quantity called typeT_v in Lee's source specification. -/
theorem typeT_v_eq_weight {s : ℕ} (F : Fin 4 → Finset α)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2)) :
    BipartiteChoice.typeT_v (supportMass s F)=combinatorialWeight s F :=
  lee_psi_eq_weight F _ (triple_core_supports_allowed F htri)

theorem typeT_z_eq_mass {s : ℕ} (F : Fin 4 → Finset α)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2)) :
    BipartiteChoice.typeT_z (supportMass s F)=1-((F 3).card:ℝ)/s := by
  unfold BipartiteChoice.typeT_z BipartiteChoice.typeT_t
  rw [support_mass_row F _ (triple_core_supports_allowed F htri) 3]

#print axioms inPT_of_triangle_core
#print axioms typeT_v_eq_weight
#print axioms typeT_z_eq_mass
end XILONAI.LeeBridge
