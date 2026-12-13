import TwoPalette

namespace XILONAI.Transversals
open Finset XILONAI.WeightedExtension
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

theorem residual_mass_none (B : ι → Finset α) (R A D : Finset α) (s : ℕ)
    (hA : ¬Disjoint R A) (hD : ¬Disjoint R D) :
    (∑ T ∈ augmentationUniverse B R A D, absoluteWeight s T)=1 := by
  classical
  have E : augmentationUniverse B R A D = {∅} := by
    ext T
    rw [augmentationUniverse,mem_minimalUniverse,mem_singleton,private_iff]
    have hn (i : {b : Bool // Disjoint R (center A D b)}) : False := by
      obtain ⟨b,hb⟩ := i
      cases b
      · exact hA hb
      · exact hD hb
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨i,_⟩ := h.2 z hz
      exact hn i
    · intro h
      subst T
      exact ⟨fun i => (hn i).elim,by simp⟩
  simp [E,absoluteWeight]

theorem residual_mass_one (B : ι → Finset α) (R A D : Finset α) (s : ℕ)
    (b : Bool) (hm : Disjoint R (center A D b)) (hn : ¬Disjoint R (center A D (!b))) :
    (∑ T ∈ augmentationUniverse B R A D, absoluteWeight s T) =
      ((exteriorPalette B (center A D b)).card:ℝ)*(1/(s:ℝ)) := by
  classical
  let P := exteriorPalette B (center A D b)
  let S := P.image (fun z => ({z}:Finset α))
  have only (i : {j : Bool // Disjoint R (center A D j)}) : i.val=b := by
    obtain ⟨j,hj⟩ := i
    cases b <;> cases j <;> first | rfl | exact (hn hj).elim
  have E : augmentationUniverse B R A D = S := by
    ext T
    rw [augmentationUniverse,mem_minimalUniverse,private_iff,show T∈S ↔ _ from mem_image]
    constructor
    · intro h
      obtain ⟨z,hz,hzp⟩ := h.1 ⟨b,hm⟩
      refine ⟨z,hzp,?_⟩
      ext w
      constructor
      · intro hw
        rwa [mem_singleton.mp hw]
      · intro hw
        obtain ⟨i,hi⟩ := h.2 w hw
        have hh : z∈residualLists B R A D i := by
          unfold residualLists
          rw [only i]
          exact hzp
        exact mem_singleton.mpr (hi.2 z hz hh).symm
    · rintro ⟨z,hz,rfl⟩
      refine ⟨fun i => ⟨z,mem_singleton_self _,?_⟩,fun w hw => ?_⟩
      · unfold residualLists
        rw [only i]
        exact hz
      · obtain rfl := mem_singleton.mp hw
        exact ⟨⟨b,hm⟩,hz,fun v hv _ => mem_singleton.mp hv⟩
  have HC : S.card=P.card := card_image_of_injOn (fun p _ q _ e =>
    mem_singleton.mp (e ▸ mem_singleton_self p))
  rw [E]
  calc
    _ = ∑ _T ∈ S, (1/(s:ℝ)) := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨z,_,rfl⟩ := mem_image.mp hT
      simp [absoluteWeight]
    _ = _ := by simp [sum_const,nsmul_eq_mul,HC,P]

theorem residual_mass_both (B : ι → Finset α) (R A D : Finset α) (s : ℕ)
    (hA : Disjoint R A) (hD : Disjoint R D) :
    let P := exteriorPalette B A
    let Q := exteriorPalette B D
    (∑ T ∈ augmentationUniverse B R A D, absoluteWeight s T) =
      ((P∩Q).card:ℝ)*(1/(s:ℝ)) +
        ((P\Q).card:ℝ)*((Q\P).card:ℝ)*(1/(s:ℝ))^2 := by
  classical
  intro P Q
  have E : augmentationUniverse B R A D = minimalUniverse (center P Q) := by
    ext T
    rw [augmentationUniverse,mem_minimalUniverse,mem_minimalUniverse,private_iff,private_iff]
    have C (b : Bool) :
        exteriorPalette B (center A D b) = center P Q b := by cases b <;> rfl
    have H (b : Bool) : Disjoint R (center A D b) := by cases b <;> assumption
    constructor
    · intro h
      exact ⟨fun b => by simpa only [residualLists,C] using h.1 ⟨b,H b⟩,
        fun z hz => by
          obtain ⟨i,hi⟩ := h.2 z hz
          exact ⟨i.val,by simpa only [residualLists,C] using hi⟩⟩
    · intro h
      exact ⟨fun i => by simpa only [residualLists,C] using h.1 i.val,
        fun z hz => by
          obtain ⟨b,hb⟩ := h.2 z hz
          exact ⟨⟨b,H b⟩,by simpa only [residualLists,C] using hb⟩⟩
  rw [E]
  exact two_palette_mass P Q s

#print axioms residual_mass_none
#print axioms residual_mass_one
#print axioms residual_mass_both
end XILONAI.Transversals
