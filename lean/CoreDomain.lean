import SupportWeight
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- A color of large support immediately gives a small hitting set. -/
theorem hit_from_color (F : ι → Finset α) (hF : ∀ i,(F i).Nonempty) (x : α) :
    ∃ T : Finset α, Hits F T ∧ T.card+ (colorSupport F x).card ≤ Fintype.card ι+1 := by
  classical
  choose f hf using hF
  let C := (univ : Finset ι) \ colorSupport F x
  let T := insert x (C.image f)
  refine ⟨T,?_,?_⟩
  · intro i
    by_cases h : x∈F i
    · exact ⟨x,mem_insert_self _ _,h⟩
    · have hC : i∈C := mem_sdiff.mpr ⟨mem_univ _,fun hi => h ((mem_colorSupport F x i).1 hi)⟩
      exact ⟨f i,mem_insert_of_mem (mem_image_of_mem _ hC),hf i⟩
  · have H : T.card≤C.card+1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    have K : C.card+(colorSupport F x).card=Fintype.card ι := by
      simpa only [C,card_univ] using
        (card_sdiff_add_card_eq_card (subset_univ (colorSupport F x)))
    omega

/-- Under deficit at most two, all positive support classes have arity at most three. -/
theorem support_arity_le_three (F : ι → Finset α) (hF : ∀ i,(F i).Nonempty)
    (hDeficit : ∀ T : Finset α, Hits F T → Fintype.card ι≤T.card+2)
    (x : α) : (colorSupport F x).card≤3 := by
  obtain ⟨T,hT,h⟩ := hit_from_color F hF x
  have H := hDeficit T hT
  omega

theorem row_support_partition (F : ι → Finset α) (i : ι) :
    (F i).card = ∑ S ∈ supportFamily F i,(supportClass F S).card := by
  classical
  have he : F i=(supportFamily F i).biUnion (supportClass F) := by
    ext x
    rw [mem_biUnion]
    constructor
    · intro hx
      exact ⟨colorSupport F x, mem_image_of_mem _ hx, mem_filter.mpr ⟨
        (mem_palette F).2 ⟨i,hx⟩,rfl⟩⟩
    · rintro ⟨S,hS,hx⟩
      have q := (mem_supportFamily F i S).1 hS |>.1
      rw [←(mem_filter.mp hx).2] at q
      exact (mem_colorSupport F x i).1 q
  exact (congrArg Finset.card he) |>.trans
    (card_biUnion (fun P _ Q _ h => supportClass_disjoint F h))

theorem normalized_row_support (F : ι → Finset α) (i : ι) (s : ℕ)
    (hs : 0<s) (hsize : (F i).card=s) :
    (∑ S ∈ supportFamily F i,((supportClass F S).card:ℝ)/s)=1 := by
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  have H : ((∑ S ∈ supportFamily F i,(supportClass F S).card : ℕ):ℝ)=s := by
    exact_mod_cast ((row_support_partition F i).symm.trans hsize)
  rw [←Nat.cast_sum,H,mul_inv_cancel₀ (by positivity)]

#print axioms support_arity_le_three
#print axioms normalized_row_support
end XILONAI.WeightedExtension
