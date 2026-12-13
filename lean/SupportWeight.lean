import CoreSupports
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

noncomputable def supportFiber (F : ι → Finset α) (Q : Finset (Finset ι)) : Finset (Finset α) :=
  choiceSets (fun q : Q => supportClass F q.val)

theorem supportFiber_pairwise (F : ι → Finset α) (Q : Finset (Finset ι)) :
    Pairwise fun P R : Q => Disjoint (supportClass F P.val) (supportClass F R.val) :=
  fun _ _ h => supportClass_disjoint F (fun e => h (Subtype.ext e))

theorem mem_supportFiber_iff (F : ι → Finset α) (Q : Finset (Finset ι)) (T : Finset α) :
    T∈supportFiber F Q ↔ T⊆palette F ∧ T.image (colorSupport F)=Q ∧
      (∀ x∈T,∀ y∈T,colorSupport F x=colorSupport F y → x=y) := by
  classical
  unfold supportFiber
  rw [mem_choiceSets_iff _ (supportFiber_pairwise F Q)]
  constructor
  · rintro ⟨rep,inside⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨q,hq⟩ := inside x hx
      exact (mem_filter.mp hq).1
    · ext S
      rw [mem_image]
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨q,hq⟩ := inside x hx
        have h := (mem_filter.mp hq).2
        rw [h]; exact q.property
      · intro h
        obtain ⟨x,hx,hp⟩ := rep ⟨S,h⟩
        exact ⟨x,hx,(mem_filter.mp hp.1).2⟩
    · intro x hx y hy he
      obtain ⟨q,hq⟩ := inside x hx
      obtain ⟨z,_,hz⟩ := rep q
      have hyq : y∈supportClass F q.val := mem_filter.mpr ⟨by
        obtain ⟨r,hr⟩ := inside y hy
        exact (mem_filter.mp hr).1, he.symm.trans (mem_filter.mp hq).2⟩
      exact (hz.2 x hx hq).trans (hz.2 y hy hyq).symm
  · rintro ⟨hP,hQ,hinj⟩
    constructor
    · intro q
      have H : q.val∈T.image (colorSupport F) := by rw [hQ]; exact q.property
      obtain ⟨x,hx,hxQ⟩ := mem_image.mp H
      exact ⟨x,hx,mem_filter.mpr ⟨hP hx,hxQ⟩,fun y hy hyQ =>
        hinj y hy x hx ((mem_filter.mp hyQ).2.trans hxQ.symm)⟩
    · intro x hx
      have hxQ := mem_image_of_mem (colorSupport F) hx
      rw [hQ] at hxQ
      exact ⟨⟨colorSupport F x,hxQ⟩,mem_filter.mpr ⟨hP hx,rfl⟩⟩

theorem minimal_universe_fibers (F : ι → Finset α) :
    minimalUniverse F=(minimalUniverse (supportFamily F)).biUnion (supportFiber F) := by
  classical
  ext T
  simp only [mem_minimalUniverse,mem_biUnion]
  constructor
  · intro ht
    exact ⟨T.image (colorSupport F),minHit_support_image F T ht,
      (mem_supportFiber_iff _ _ _).mpr ⟨minHit_palette _ ht,rfl,
        fun _ hx _ hy he => support_inj_on_minHit F T ht hx hy he⟩⟩
  · rintro ⟨Q,hQ,hT⟩
    obtain ⟨_,hImage,hinj⟩ := (mem_supportFiber_iff _ _ _).mp hT
    exact minHit_from_representatives F T (hImage.symm ▸ hQ) hinj

theorem supportFiber_disjoint (F : ι → Finset α) :
    Pairwise fun P Q => Disjoint (supportFiber F P) (supportFiber F Q) := by
  intro P Q ne
  exact disjoint_left.mpr fun T hp hq =>
    ne (((mem_supportFiber_iff _ _ _).mp hp).2.1.symm.trans
      ((mem_supportFiber_iff _ _ _).mp hq).2.1)

theorem sum_supportFiber (F : ι → Finset α) (Q : Finset (Finset ι)) (s : ℕ) :
    ∑ T∈supportFiber F Q,absoluteWeight s T =
      ∏ q : Q, ((supportClass F q.val).card:ℝ)/s := by
  classical
  calc
    _ = ∑ _T∈supportFiber F Q,(1/(s:ℝ))^Fintype.card Q := by
      apply sum_congr rfl
      intro T hT
      unfold absoluteWeight
      rw [card_choiceSet _ (supportFiber_pairwise F Q) _ hT]
    _ = _ := by
      unfold supportFiber
      rw [sum_const,nsmul_eq_mul,card_choiceSets _ (supportFiber_pairwise F Q),prod_div_distrib,
        prod_const,card_univ,Nat.cast_prod,div_pow,one_pow,mul_one_div]

/-- Exact support-polynomial interpretation; no numerical threshold is used. -/
theorem weight_support_polynomial (F : ι → Finset α) (s : ℕ) :
    combinatorialWeight s F =
      ∑ Q∈minimalUniverse (supportFamily F),∏ q : Q, ((supportClass F q.val).card:ℝ)/s := by
  classical
  unfold combinatorialWeight
  rw [minimal_universe_fibers F,sum_biUnion]
  · apply sum_congr rfl
    intro Q _
    exact sum_supportFiber F Q s
  · intro P _ Q _ h
    exact supportFiber_disjoint F h

#print axioms weight_support_polynomial
end XILONAI.WeightedExtension
