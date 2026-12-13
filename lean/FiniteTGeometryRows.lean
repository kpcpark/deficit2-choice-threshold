import FiniteTAtomRows
import FiniteTFastAudit
namespace XILONAI.FiniteT
open Finset BipartiteChoice XILONAI.LeeBridge
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

def atoms (F : Fin 4 → Finset α) (m : ℕ) : ℕ :=
  (XILONAI.WeightedExtension.supportClass F (unmask m)).card

theorem atom_row (F : Fin 4 → Finset α)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2)) (i : Fin 4) :
    (∑ Q∈suppT.filter (fun Q => i∈Q), (XILONAI.WeightedExtension.supportClass F Q).card)
      = (F i).card := by
  classical
  have H := support_mass_row (F:=F) (s:=1) suppT (triple_core_supports_allowed F htri) i
  simp only [supportMass,Nat.cast_one,div_one,←Nat.cast_sum] at H
  exact_mod_cast H

theorem atom_rows_geometry (F : Fin 4 → Finset α)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2)) :
    let u := atoms F
    u 1+u 3+u 5+u 9+u 11+u 13=(F 0).card ∧
    u 2+u 3+u 6+u 10+u 11+u 14=(F 1).card ∧
    u 4+u 5+u 6+u 12+u 13+u 14=(F 2).card ∧
    u 8+u 9+u 10+u 11+u 12+u 13+u 14=(F 3).card := by
  classical
  dsimp only
  constructor
  · let row : List (Finset (Fin 4)) := [unmask 1,unmask 3,unmask 5,unmask 9,unmask 11,unmask 13]
    have E : suppT.filter (fun Q => (0:Fin 4)∈Q) = row.toFinset := by decide +kernel
    have N : row.Nodup := by decide +kernel
    have H := atom_row F htri 0
    rw [E,List.sum_toFinset _ N] at H
    simpa only [row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,atoms,add_assoc] using H
  constructor
  · let row : List (Finset (Fin 4)) := [unmask 2,unmask 3,unmask 6,unmask 10,unmask 11,unmask 14]
    have E : suppT.filter (fun Q => (1:Fin 4)∈Q) = row.toFinset := by decide +kernel
    have N : row.Nodup := by decide +kernel
    have H := atom_row F htri 1
    rw [E,List.sum_toFinset _ N] at H
    simpa only [row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,atoms,add_assoc] using H
  constructor
  · let row : List (Finset (Fin 4)) := [unmask 4,unmask 5,unmask 6,unmask 12,unmask 13,unmask 14]
    have E : suppT.filter (fun Q => (2:Fin 4)∈Q) = row.toFinset := by decide +kernel
    have N : row.Nodup := by decide +kernel
    have H := atom_row F htri 2
    rw [E,List.sum_toFinset _ N] at H
    simpa only [row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,atoms,add_assoc] using H
  · let row : List (Finset (Fin 4)) := [unmask 8,unmask 9,unmask 10,unmask 11,unmask 12,unmask 13,unmask 14]
    have E : suppT.filter (fun Q => (3:Fin 4)∈Q) = row.toFinset := by decide +kernel
    have N : row.Nodup := by decide +kernel
    have H := atom_row F htri 3
    rw [E,List.sum_toFinset _ N] at H
    simpa only [row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,atoms,add_assoc] using H


theorem positive_pair_of_supports (F : Fin 4 → Finset α)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2))
    (i j : Fin 4) (m n : ℕ)
    (hclass : ∀ Q∈suppT, i∈Q → j∈Q → Q=unmask m ∨ Q=unmask n)
    (hpair : (F i∩F j).Nonempty) : 0<atoms F m+atoms F n := by
  obtain ⟨x,hx⟩ := hpair
  have hi := (mem_inter.mp hx).1
  have hj := (mem_inter.mp hx).2
  have hp := (XILONAI.WeightedExtension.mem_palette F).2 ⟨i,hi⟩
  let Q := XILONAI.WeightedExtension.colorSupport F x
  have hQ : Q∈suppT :=
    triple_core_supports_allowed F htri (mem_image.mpr ⟨x,hp,rfl⟩)
  have hc : x ∈ XILONAI.WeightedExtension.supportClass F Q := mem_filter.mpr ⟨hp,rfl⟩
  rcases hclass Q hQ
      ((XILONAI.WeightedExtension.mem_colorSupport F x i).2 hi)
      ((XILONAI.WeightedExtension.mem_colorSupport F x j).2 hj) with h|h
  · have H : 0<atoms F m := card_pos.mpr ⟨x,h ▸ hc⟩
    omega
  · have H : 0<atoms F n := card_pos.mpr ⟨x,h ▸ hc⟩
    omega

theorem finite_geometric_candidate (F : Fin 4 → Finset α) (s : ℕ)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2))
    (h0 : (F 0).card=s) (h1 : (F 1).card=s) (h2 : (F 2).card=s) (h3 : (F 3).card≤s)
    (h01 : (F 0∩F 1).Nonempty) (h02 : (F 0∩F 2).Nonempty) (h12 : (F 1∩F 2).Nonempty) :
    let u := atoms F
    let a := u 3+u 11
    let b := u 5+u 13
    let c := u 6+u 14
    let z := #[0,u 1,u 2,u 3,u 4,u 5,u 6,0,u 8,u 9,u 10,u 11,u 12,u 13,u 14,0]
    0<a ∧ 0<b ∧ 0<c ∧ a+b≤s ∧ a+c≤s ∧ b+c≤s ∧
      (s-(F 3).card,z)∈choices s (triangleCoeffs s a b c) triangleMasks 0 (Array.replicate 16 0) := by
  dsimp only
  have p01 := positive_pair_of_supports F htri 0 1 3 11 (by decide +kernel) h01
  have p02 := positive_pair_of_supports F htri 0 2 5 13 (by decide +kernel) h02
  have p12 := positive_pair_of_supports F htri 1 2 6 14 (by decide +kernel) h12
  obtain ⟨H0,H1,H2,H3⟩ := atom_rows_geometry F htri
  refine ⟨p01,p02,p12,?_⟩
  have H := atom_profile_mem s (atoms F) (H0.trans h0) (H1.trans h1) (H2.trans h2) (H3.trans_le h3)
  simpa only [H3] using H

#print axioms atom_rows_geometry
#print axioms finite_geometric_candidate
end XILONAI.FiniteT
