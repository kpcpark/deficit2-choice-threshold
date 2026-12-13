import TSStrictBridge
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

def palette {δ : Type*} [Fintype δ] (F : δ → Finset α) : Finset α :=
  Finset.univ.biUnion F

theorem mem_palette {δ : Type*} [Fintype δ] (F : δ → Finset α) {x : α} :
    x∈palette F ↔ ∃ i,x∈F i := by
  simp [palette,Finset.mem_biUnion]

theorem minHit_palette {δ : Type*} [Fintype δ] (F : δ → Finset α) {T : Finset α}
    (h : MinHit F T) : T⊆palette F := by
  intro x hx
  obtain ⟨i,hi⟩ := (private_iff F T).mp h |>.2 x hx
  exact (mem_palette F).2 ⟨i,hi.1⟩

theorem cut_minHit_left (F : ι → Finset α) (G : κ → Finset α)
    (hD : Disjoint (palette F) (palette G)) {T : Finset α}
    (h : MinHit (Sum.elim F G) T) : MinHit F (T∩palette F) := by
  obtain ⟨hHit,hPriv⟩ := (private_iff _ _).mp h
  apply (private_iff _ _).2
  constructor
  · intro i
    obtain ⟨x,hx,hxi⟩ := hHit (.inl i)
    exact ⟨x,mem_inter.mpr ⟨hx,(mem_palette F).2 ⟨i,hxi⟩⟩,hxi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hPriv x (mem_inter.mp hx).1
    cases i with
    | inl i => exact ⟨i,hi.1,fun y hy hyi => hi.2 y (mem_inter.mp hy).1 hyi⟩
    | inr i => exact False.elim (disjoint_left.mp hD (mem_inter.mp hx).2 ((mem_palette G).2 ⟨i,hi.1⟩))

theorem cut_minHit_right (F : ι → Finset α) (G : κ → Finset α)
    (hD : Disjoint (palette F) (palette G)) {T : Finset α}
    (h : MinHit (Sum.elim F G) T) : MinHit G (T∩palette G) := by
  obtain ⟨hHit,hPriv⟩ := (private_iff _ _).mp h
  apply (private_iff _ _).2
  constructor
  · intro i
    obtain ⟨x,hx,hxi⟩ := hHit (.inr i)
    exact ⟨x,mem_inter.mpr ⟨hx,(mem_palette G).2 ⟨i,hxi⟩⟩,hxi⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hPriv x (mem_inter.mp hx).1
    cases i with
    | inl i => exact False.elim (disjoint_left.mp hD ((mem_palette F).2 ⟨i,hi.1⟩) (mem_inter.mp hx).2)
    | inr i => exact ⟨i,hi.1,fun y hy hyi => hi.2 y (mem_inter.mp hy).1 hyi⟩

theorem union_minHit (F : ι → Finset α) (G : κ → Finset α)
    (hD : Disjoint (palette F) (palette G)) {L R : Finset α}
    (hL : MinHit F L) (hR : MinHit G R) : MinHit (Sum.elim F G) (L∪R) := by
  have FL := minHit_palette F hL
  have GR := minHit_palette G hR
  obtain ⟨hHitL,hPrivL⟩ := (private_iff _ _).mp hL
  obtain ⟨hHitR,hPrivR⟩ := (private_iff _ _).mp hR
  apply (private_iff _ _).2
  constructor
  · rintro (i|i)
    · obtain ⟨x,hx,hi⟩ := hHitL i
      exact ⟨x,mem_union_left _ hx,hi⟩
    · obtain ⟨x,hx,hi⟩ := hHitR i
      exact ⟨x,mem_union_right _ hx,hi⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,hi⟩ := hPrivL x hx
      refine ⟨.inl i,hi.1,fun y hy hyi => ?_⟩
      rcases mem_union.mp hy with hy | hy
      · exact hi.2 y hy hyi
      · exact False.elim (disjoint_left.mp hD ((mem_palette F).2 ⟨i,hyi⟩) (GR hy))
    · obtain ⟨i,hi⟩ := hPrivR x hx
      refine ⟨.inr i,hi.1,fun y hy hyi => ?_⟩
      rcases mem_union.mp hy with hy | hy
      · exact False.elim (disjoint_left.mp hD (FL hy) ((mem_palette G).2 ⟨i,hyi⟩))
      · exact hi.2 y hy hyi

private theorem cut_identity {P Q L R : Finset α} (hD : Disjoint P Q)
    (hL : L⊆P) (hR : R⊆Q) : (L∪R)∩P=L := by
  ext x
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨hx|hx,hp⟩
    · exact hx
    · exact False.elim (disjoint_left.mp hD hp (hR hx))
  · exact fun hx => ⟨Or.inl hx,hL hx⟩

theorem minimal_universe_product (F : ι → Finset α) (G : κ → Finset α)
    (hD : Disjoint (palette F) (palette G)) :
    minimalUniverse (Sum.elim F G) =
      (minimalUniverse F ×ˢ minimalUniverse G).image (fun z => z.1∪z.2) := by
  classical
  ext T
  rw [mem_minimalUniverse,mem_image]
  constructor
  · intro h
    refine ⟨(T∩palette F,T∩palette G),mem_product.mpr ⟨
      (mem_minimalUniverse _ _).mpr (cut_minHit_left F G hD h),
      (mem_minimalUniverse _ _).mpr (cut_minHit_right F G hD h)⟩,?_⟩
    ext x
    simp only [mem_union,mem_inter]
    constructor
    · rintro (⟨hx,_⟩|⟨hx,_⟩) <;> exact hx
    · intro hx
      obtain ⟨i,hi⟩ := (private_iff _ _).mp h |>.2 x hx
      cases i with
      | inl i => exact Or.inl ⟨hx,(mem_palette F).2 ⟨i,hi.1⟩⟩
      | inr i => exact Or.inr ⟨hx,(mem_palette G).2 ⟨i,hi.1⟩⟩
  · rintro ⟨⟨L,R⟩,h,rfl⟩
    exact union_minHit F G hD ((mem_minimalUniverse _ _).mp (mem_product.mp h).1)
      ((mem_minimalUniverse _ _).mp (mem_product.mp h).2)

theorem weight_disjoint_product (F : ι → Finset α) (G : κ → Finset α)
    (hD : Disjoint (palette F) (palette G)) (s : ℕ) :
    combinatorialWeight s (Sum.elim F G)=combinatorialWeight s F*combinatorialWeight s G := by
  classical
  unfold combinatorialWeight
  rw [minimal_universe_product F G hD,sum_image]
  · rw [sum_product,Finset.sum_mul]
    apply sum_congr rfl
    intro L hL
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro R hR
    have HD := hD.mono (minHit_palette _ ((mem_minimalUniverse _ _).mp hL))
      (minHit_palette _ ((mem_minimalUniverse _ _).mp hR))
    unfold absoluteWeight
    rw [card_union_of_disjoint HD,pow_add]
  · rintro ⟨L,R⟩ h ⟨L',R'⟩ h' e
    have FL := minHit_palette F ((mem_minimalUniverse _ _).mp (mem_product.mp h).1)
    have GR := minHit_palette G ((mem_minimalUniverse _ _).mp (mem_product.mp h).2)
    have FL' := minHit_palette F ((mem_minimalUniverse _ _).mp (mem_product.mp h').1)
    have GR' := minHit_palette G ((mem_minimalUniverse _ _).mp (mem_product.mp h').2)
    apply Prod.ext
    · exact (cut_identity hD FL GR).symm.trans (congrArg (fun T => T∩palette F) e |>.trans
        (cut_identity hD FL' GR'))
    · change L∪R=L'∪R' at e
      rw [union_comm L R,union_comm L' R'] at e
      exact (cut_identity hD.symm GR FL).symm.trans (congrArg (fun T => T∩palette G) e |>.trans
        (cut_identity hD.symm GR' FL'))

#print axioms weight_disjoint_product
end XILONAI.WeightedExtension
