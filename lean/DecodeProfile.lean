import GeometryInventory

namespace XILONAI.LowCollision
open Finset
set_option linter.unusedSectionVars false
variable {ι : Type*} [DecidableEq ι]

theorem profile_length (I : Finset ι) (u v : ι → ℕ) :
    (sorted (irregularRows I u v)).length =
      (I.filter fun i => (u i,v i) ≠ (1,1)).card := by
  rw [(sorted_perm _).length_eq]
  simp [irregularRows]

theorem profile_mem (I : Finset ι) (u v : ι → ℕ) (r : Row) :
    r ∈ sorted (irregularRows I u v) ↔
      ∃ i ∈ I, (u i,v i) = r ∧ r ≠ (1,1) := by
  rw [(sorted_perm _).mem_iff]
  simp only [irregularRows, List.mem_map, Finset.mem_toList, mem_filter]
  constructor
  · rintro ⟨i,⟨hi,hneq⟩,rfl⟩
    exact ⟨i,hi,rfl,hneq⟩
  · rintro ⟨i,hi,rfl,hneq⟩
    exact ⟨i,⟨hi,hneq⟩,rfl⟩

theorem profile_nil (I : Finset ι) (u v : ι → ℕ)
    (h : sorted (irregularRows I u v) = []) :
    ∀ i ∈ I, (u i,v i) = (1,1) := by
  intro i hi
  by_contra hn
  have H := (profile_mem I u v (u i,v i)).mpr ⟨i,hi,rfl,hn⟩
  simp [h] at H

theorem profile_one (I : Finset ι) (u v : ι → ℕ) (p : Row)
    (h : sorted (irregularRows I u v) = [p]) :
    ∃ i ∈ I, (u i,v i) = p ∧ ∀ j ∈ I, j≠i → (u j,v j)=(1,1) := by
  obtain ⟨i,hi,hip,hn⟩ := (profile_mem I u v p).mp (by simp [h])
  let J := I.filter fun j => (u j,v j) ≠ (1,1)
  have hc : J.card=1 := by rw [←profile_length I u v, h]; rfl
  have hij : ({i}:Finset ι) ⊆ J := Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hi,hip ▸ hn⟩)
  have H : ({i}:Finset ι) = J := eq_of_subset_of_card_le hij (by simp [hc])
  refine ⟨i,hi,hip,fun j hj hji => ?_⟩
  by_contra hjn
  have hm : j ∈ J := Finset.mem_filter.mpr ⟨hj,hjn⟩
  rw [←H,Finset.mem_singleton] at hm
  exact hji hm

theorem profile_two (I : Finset ι) (u v : ι → ℕ) (p q : Row) (hpq : p ≠ q)
    (h : sorted (irregularRows I u v) = [p,q]) :
    ∃ i ∈ I, ∃ j ∈ I, i≠j ∧ (u i,v i)=p ∧ (u j,v j)=q ∧
      ∀ k ∈ I, k≠i → k≠j → (u k,v k)=(1,1) := by
  obtain ⟨i,hi,hip,hn⟩ := (profile_mem I u v p).mp (by simp [h])
  obtain ⟨j,hj,hjp,hm⟩ := (profile_mem I u v q).mp (by simp [h])
  have hij : i≠j := fun e => hpq (hip.symm.trans (e ▸ hjp))
  let J := I.filter fun j => (u j,v j) ≠ (1,1)
  have hc : J.card=2 := by rw [←profile_length I u v,h]; rfl
  have hsub : ({i,j}:Finset ι) ⊆ J := by
    intro k hk
    rcases (Finset.mem_insert.mp hk) with rfl | hk
    · exact Finset.mem_filter.mpr ⟨hi,hip ▸ hn⟩
    · obtain rfl := Finset.mem_singleton.mp hk
      exact Finset.mem_filter.mpr ⟨hj,hjp ▸ hm⟩
  have H : ({i,j}:Finset ι) = J := eq_of_subset_of_card_le hsub (by simp [hc,hij])
  refine ⟨i,hi,j,hj,hij,hip,hjp,fun k hk hki hkj => ?_⟩
  by_contra hkn
  have hh : k ∈ J := Finset.mem_filter.mpr ⟨hk,hkn⟩
  simp [←H,hki,hkj] at hh

#print axioms profile_two
end XILONAI.LowCollision
