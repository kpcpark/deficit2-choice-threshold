import FiniteTWeightExact
namespace XILONAI.FiniteT
open Finset XILONAI.LeeBridge XILONAI.WeightedExtension
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

def project (Q : Finset (Fin 4)) : Finset (Fin 3) :=
  univ.filter (fun i => (⟨i.val,by omega⟩ : Fin 4)∈Q)

private theorem projection_table :
    ∀ (k : Fin 7), k.val≠0 → (decode3 k.val).Nonempty ∧
      ∀ Q : Finset (Fin 4), project Q=decode3 k.val ↔
       Q=unmask k.val ∨ Q=unmask (k.val+8) := by decide +kernel

theorem trim_support (F : Fin 4 → Finset α) (x : α) :
    colorSupport (trimCore F) x=project (colorSupport F x) := by
  ext i
  simp only [mem_colorSupport,project,mem_filter,mem_univ,true_and,trimCore]

theorem triangle_counts_split (F : Fin 4 → Finset α) (k : Fin 7) (hk : k.val≠0) :
    (supportClass (trimCore F) (decode3 k.val)).card = atoms F k.val + atoms F (k.val+8) := by
  have P := (projection_table k hk).2
  have he : supportClass (trimCore F) (decode3 k.val) =
      supportClass F (unmask k.val) ∪ supportClass F (unmask (k.val+8)) := by
    ext x
    simp only [supportClass,mem_filter,mem_union,trim_support]
    constructor
    · rintro ⟨hp,hq⟩
      obtain ⟨i,hi⟩ := (mem_palette _).1 hp
      have hp' : x∈palette F := (mem_palette F).2 ⟨⟨i.val,by omega⟩,hi⟩
      rcases (P _).1 hq with h|h
      · exact Or.inl ⟨hp',h⟩
      · exact Or.inr ⟨hp',h⟩
    · intro H
      have hp' : project (colorSupport F x)=decode3 k.val :=
        (P _).2 (H.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))
      refine ⟨?_,hp'⟩
      obtain ⟨i,hi⟩ := (projection_table k hk).1
      have hh := (mem_filter.mp (hp'.symm ▸ hi)).2
      exact (mem_palette _).2 ⟨i,(mem_colorSupport F x _).1 hh⟩
  have Hneq : ∀ (k : Fin 7), unmask k.val ≠ unmask (k.val+8) := by decide +kernel
  rw [he,card_union_of_disjoint (supportClass_disjoint F (Hneq k))]
  rfl

theorem three_core_scaled (F : Fin 4 → Finset α) (s : ℕ) (hs : 0<s)
    (ht : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2))
    (h0 : (F 0).card=s) (h1 : (F 1).card=s) (h2 : (F 2).card=s) :
    let u := atoms F
    let x := triangleCoeffs s (u 3+u 11) (u 5+u 13) (u 6+u 14)
    combinatorialWeight s (trimCore F)*(s:ℝ)^3 = (evalTerms s 3 x triCoverTerms:ℝ) := by
  dsimp only
  have H := three_core_scaled_raw (trimCore F) s hs (by exact ht)
  dsimp only at H
  have E1 := triangle_counts_split F 1 (by decide)
  have E2 := triangle_counts_split F 2 (by decide)
  have E3 := triangle_counts_split F 3 (by decide)
  have E4 := triangle_counts_split F 4 (by decide)
  have E5 := triangle_counts_split F 5 (by decide)
  have E6 := triangle_counts_split F 6 (by decide)
  change (supportClass (trimCore F) (decode3 1)).card = atoms F 1+atoms F 9 at E1
  change (supportClass (trimCore F) (decode3 2)).card = atoms F 2+atoms F 10 at E2
  change (supportClass (trimCore F) (decode3 3)).card = atoms F 3+atoms F 11 at E3
  change (supportClass (trimCore F) (decode3 4)).card = atoms F 4+atoms F 12 at E4
  change (supportClass (trimCore F) (decode3 5)).card = atoms F 5+atoms F 13 at E5
  change (supportClass (trimCore F) (decode3 6)).card = atoms F 6+atoms F 14 at E6
  rw [E1,E2,E3,E4,E5,E6] at H
  obtain ⟨A0,A1,A2,_⟩ := atom_rows_geometry F ht
  rw [h0] at A0; rw [h1] at A1; rw [h2] at A2
  have K1 : s-(atoms F 3+atoms F 11)-(atoms F 5+atoms F 13) = atoms F 1+atoms F 9 := by omega
  have K2 : s-(atoms F 3+atoms F 11)-(atoms F 6+atoms F 14) = atoms F 2+atoms F 10 := by omega
  have K4 : s-(atoms F 5+atoms F 13)-(atoms F 6+atoms F 14) = atoms F 4+atoms F 12 := by omega
  simpa only [triangleCoeffs,K1,K2,K4] using H

#print axioms triangle_counts_split
#print axioms three_core_scaled
end XILONAI.FiniteT
