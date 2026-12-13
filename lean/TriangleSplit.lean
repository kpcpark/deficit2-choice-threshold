import TriangleLeaves
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

def coreWithCenter (D : κ → Finset α) (A : Finset α) : κ ⊕ Unit → Finset α :=
  Sum.elim D (fun _ => A)

noncomputable def residualOK (B : ι → Finset α) (D : κ → Finset α) (A R U : Finset α) : Prop := by
  classical
  exact if Meet R A then MinHit D U else MinHit (coreWithCenter D (A \ palette B)) U

theorem residual_outside (B : ι → Finset α) (D : κ → Finset α) (A R U : Finset α)
    (hBD : Disjoint (palette B) (palette D)) (hu : residualOK B D A R U) :
    Disjoint U (palette B) := by
  classical
  by_cases H : Meet R A
  · have hh : MinHit D U := by simpa [residualOK,H] using hu
    exact hBD.symm.mono (minHit_palette D hh) (fun _ h => h)
  · have hh : MinHit (coreWithCenter D (A \ palette B)) U := by simpa [residualOK,H] using hu
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨i,hi⟩ := (private_iff _ _).mp hh |>.2 x hx
    cases i with
    | inl i => exact disjoint_left.mp hBD hb ((mem_palette D).2 ⟨i,hi.1⟩)
    | inr i => exact (mem_sdiff.mp hi.1).2 hb

theorem leaf_cut_choice (B : ι → Finset α) (D : κ → Finset α) (A T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (ht : MinHit (centeredFamily B D A) T) : T∩palette B∈choiceSets B := by
  apply (mem_choiceSets_iff B hB _).mpr
  constructor
  · intro i
    obtain ⟨x,hx,hxi⟩ := ht.1 (.inl i)
    refine ⟨x,mem_inter.mpr ⟨hx,(mem_palette B).2 ⟨i,hxi⟩⟩,hxi,?_⟩
    intro y hy hyi
    exact private_leaf_collision B D A T hB hBD ht i (mem_inter.mp hy).1 hx hyi hxi
  · intro x hx
    exact (mem_palette B).1 (mem_inter.mp hx).2

theorem split_centered_minHit (B : ι → Finset α) (D : κ → Finset α) (A T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (ht : MinHit (centeredFamily B D A) T) :
    residualOK B D A (T∩palette B) (T \ palette B) := by
  classical
  let R := T∩palette B
  let U := T \ palette B
  have K := (private_iff _ _).mp ht
  have hD (i : κ) : Meet U (D i) := by
    obtain ⟨x,hx,hi⟩ := K.1 (.inr (.inl i))
    exact ⟨x,mem_sdiff.mpr ⟨hx,fun hp => disjoint_left.mp hBD hp ((mem_palette D).2 ⟨i,hi⟩)⟩,hi⟩
  have hPriv (x : α) (hx : x∈U) :
      (∃ i,Private U (D i) x) ∨ Private U (A \ palette B) x := by
    obtain ⟨i,hi⟩ := K.2 x (mem_sdiff.mp hx).1
    rcases i with i | (i | i)
    · exact False.elim ((mem_sdiff.mp hx).2 ((mem_palette B).2 ⟨i,hi.1⟩))
    · exact .inl ⟨i,hi.1,fun y hy hyi => hi.2 y (mem_sdiff.mp hy).1 hyi⟩
    · exact .inr ⟨mem_sdiff.mpr ⟨hi.1,(mem_sdiff.mp hx).2⟩,
        fun y hy hyA => hi.2 y (mem_sdiff.mp hy).1 (mem_sdiff.mp hyA).1⟩
  by_cases HA : Meet R A
  · have H : MinHit D U := by
      apply (private_iff _ _).mpr
      refine ⟨hD,?_⟩
      intro x hx
      obtain ⟨i,hi⟩ := K.2 x (mem_sdiff.mp hx).1
      rcases i with i | (i | i)
      · exact False.elim ((mem_sdiff.mp hx).2 ((mem_palette B).2 ⟨i,hi.1⟩))
      · exact ⟨i,hi.1,fun y hy hyi => hi.2 y (mem_sdiff.mp hy).1 hyi⟩
      · obtain ⟨a,ha,haA⟩ := HA
        have E := hi.2 a (mem_inter.mp ha).1 haA
        exact False.elim ((mem_sdiff.mp hx).2 (E ▸ (mem_inter.mp ha).2))
    simpa [residualOK,R,U] using show residualOK B D A R U from by simpa [residualOK,HA] using H
  · have H : MinHit (coreWithCenter D (A \ palette B)) U := by
      apply (private_iff _ _).mpr
      constructor
      · rintro (i|u)
        · exact hD i
        · obtain ⟨a,ha,haA⟩ := K.1 (.inr (.inr ()))
          have ha' : a∉palette B := fun h => HA ⟨a,mem_inter.mpr ⟨ha,h⟩,haA⟩
          exact ⟨a,mem_sdiff.mpr ⟨ha,ha'⟩,mem_sdiff.mpr ⟨haA,ha'⟩⟩
      · intro x hx
        rcases hPriv x hx with ⟨i,hi⟩ | hi
        · exact ⟨.inl i,hi⟩
        · exact ⟨.inr (),hi⟩
    simpa [R,U] using show residualOK B D A R U from by simpa [residualOK,HA] using H

#print axioms split_centered_minHit
end XILONAI.WeightedExtension
