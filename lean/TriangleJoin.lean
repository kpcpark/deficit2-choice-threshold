import TriangleSplit
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

theorem choice_inside_palette (B : ι → Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    {R : Finset α} (hR : R∈choiceSets B) : R⊆palette B := by
  intro x hx
  exact (mem_palette B).2 ((mem_choiceSets_iff B hB R).mp hR |>.2 x hx)

theorem join_centered_minHit (B : ι → Finset α) (D : κ → Finset α) (A R U : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (hR : R∈choiceSets B) (hU : residualOK B D A R U) :
    MinHit (centeredFamily B D A) (R∪U) := by
  classical
  have ha := choice_inside_palette B hB hR
  have hu := residual_outside B D A R U hBD hU
  obtain ⟨rep,inside⟩ := (mem_choiceSets_iff B hB R).mp hR
  have DH : Hits D U := by
    by_cases H : Meet R A
    · have h : MinHit D U := by simpa [residualOK,H] using hU
      exact h.1
    · have h : MinHit (coreWithCenter D (A \ palette B)) U := by simpa [residualOK,H] using hU
      exact fun i => h.1 (.inl i)
  apply (private_iff _ _).mpr
  constructor
  · intro j
    rcases j with i | (i | u)
    · obtain ⟨x,hx,hxi⟩ := rep i
      exact ⟨x,mem_union_left _ hx,hxi.1⟩
    · obtain ⟨x,hx,hxi⟩ := DH i
      exact ⟨x,mem_union_right _ hx,hxi⟩
    · by_cases H : Meet R A
      · obtain ⟨x,hx,hxA⟩ := H
        exact ⟨x,mem_union_left _ hx,hxA⟩
      · have h : MinHit (coreWithCenter D (A \ palette B)) U := by simpa [residualOK,H] using hU
        obtain ⟨x,hx,hxA⟩ := h.1 (.inr ())
        exact ⟨x,mem_union_right _ hx,(mem_sdiff.mp hxA).1⟩
  · intro x hx
    have dpriv {x : α} {i : κ} (p : Private U (D i) x) :
        Private (R∪U) (D i) x := by
      refine ⟨p.1,fun y hy hyi => ?_⟩
      rcases mem_union.mp hy with hy | hy
      · exact False.elim (disjoint_left.mp hBD (ha hy) ((mem_palette D).2 ⟨i,hyi⟩))
      · exact p.2 y hy hyi
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,hxi⟩ := inside x hx
      obtain ⟨a,ha',hp⟩ := rep i
      have ex := hp.2 x hx hxi
      refine ⟨.inl i,hxi,fun y hy hyi => ?_⟩
      rcases mem_union.mp hy with hy | hy
      · exact (hp.2 y hy hyi).trans ex.symm
      · exact False.elim (disjoint_left.mp hu hy ((mem_palette B).2 ⟨i,hyi⟩))
    · by_cases H : Meet R A
      · have h : MinHit D U := by simpa [residualOK,H] using hU
        obtain ⟨i,hi⟩ := (private_iff _ _).mp h |>.2 x hx
        exact ⟨.inr (.inl i),dpriv hi⟩
      · have h : MinHit (coreWithCenter D (A \ palette B)) U := by simpa [residualOK,H] using hU
        obtain ⟨i,hi⟩ := (private_iff _ _).mp h |>.2 x hx
        rcases i with i | i
        · exact ⟨.inr (.inl i),dpriv hi⟩
        · refine ⟨.inr (.inr ()),(mem_sdiff.mp hi.1).1,fun y hy hyi => ?_⟩
          rcases mem_union.mp hy with hy | hy
          · exact False.elim (H ⟨y,hy,hyi⟩)
          · exact hi.2 y hy (mem_sdiff.mpr ⟨hyi,fun hyB => disjoint_left.mp hu hy hyB⟩)

noncomputable def centeredFiber (B : ι → Finset α) (D : κ → Finset α) (A R : Finset α) :
    Finset (Finset α) := by
  classical
  exact if Meet R A then minimalUniverse D else minimalUniverse (coreWithCenter D (A \ palette B))

theorem mem_centeredFiber (B : ι → Finset α) (D : κ → Finset α) (A R U : Finset α) :
    U∈centeredFiber B D A R ↔ residualOK B D A R U := by
  classical
  by_cases H : Meet R A <;> simp [centeredFiber,residualOK,H,mem_minimalUniverse]

theorem centered_universe (B : ι → Finset α) (D : κ → Finset α) (A : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D)) :
    minimalUniverse (centeredFamily B D A) =
      (choiceSets B).biUnion (fun R => (centeredFiber B D A R).image (fun U => R∪U)) := by
  classical
  ext T
  rw [mem_minimalUniverse,mem_biUnion]
  constructor
  · intro h
    refine ⟨T∩palette B,leaf_cut_choice B D A T hB hBD h,mem_image.mpr ?_⟩
    exact ⟨T \ palette B,(mem_centeredFiber _ _ _ _ _).mpr
      (split_centered_minHit B D A T hB hBD h),by
        ext x
        simp only [mem_union,mem_inter,mem_sdiff]
        tauto⟩
  · rintro ⟨R,hR,hm⟩
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hm
    exact join_centered_minHit B D A R U hB hBD hR ((mem_centeredFiber _ _ _ _ _).mp hU)

#print axioms centered_universe
end XILONAI.WeightedExtension
