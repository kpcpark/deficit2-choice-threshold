import CanonicalPublishedStatement
import Lean.Util.CollectAxioms

namespace XILONAI.Reviewer
open Finset BipartiteChoice
set_option autoImplicit false

/-- Independent formulation for the comparison, written directly with
natural-number colors and all cross edges of the complete bipartite graph. -/
def expectedChoosable (s n : ℕ) : Prop :=
  ∀ (L : Fin (s+2) → Finset ℕ) (R : Fin n → Finset ℕ),
    (∀ i,(L i).card=s) → (∀ j,(R j).card=s) →
    ∃ (x : Fin (s+2) → ℕ) (y : Fin n → ℕ),
      (∀ i,x i∈L i) ∧ (∀ j,y j∈R j) ∧ (∀ i j,x i≠y j)

def expectedBoundary (s : ℕ) : ℕ :=
  s^s+(s-2)^s+s*(s-2)^(s-2)-2*(s-1)^s

theorem unchoosable_mono (s m n : ℕ) (hmn : m≤n)
    (h : ¬expectedChoosable s m) : ¬expectedChoosable s n := by
  classical
  intro hn
  apply h
  intro F R hF hR
  let R' : Fin n → Finset ℕ := fun j =>
    if h : j.val<m then R ⟨j.val,h⟩ else F ⟨0,by omega⟩
  have hU : ∀ i,(R' i).card=s := by
    intro i
    unfold R'
    split
    · exact hR _
    · exact hF _
  have E (j : Fin m) : R' (Fin.castLE hmn j)=R j := by
    simp [R',j.isLt]
  obtain ⟨l,q,hl,hq,hdis⟩ := hn F R' hF hU
  refine ⟨l,fun j => q (Fin.castLE hmn j),hl,?_,?_⟩
  · intro j
    rw [←E j]
    exact hq _
  · intro i j
    exact hdis i _

theorem exact_edge_boundary (s n : ℕ) (hs : 6≤s) :
    (¬expectedChoosable s n) ↔ expectedBoundary s≤n := by
  classical
  constructor
  · intro h
    apply (XILONAI.DeficitFocus.canonical_sharp_boundary s n hs).1
    by_contra ng
    apply h
    intro F R hF hR
    by_contra no
    exact ng ⟨ℕ,inferInstance,F,R,hF,hR,no⟩
  · intro h
    apply unchoosable_mono s _ n h
    have H := canonicalB2_nonchoosable_U2 s (by omega)
    rw [←XILONAI.DeficitFocus.canonical_eq_published_U2 s (by omega)] at H
    exact H

theorem boundary_six : expectedBoundary 6 = 21038 := by decide
theorem boundary_seven : expectedBoundary 7 = 363671 := by decide

example : expectedChoosable 6 21037 := by
  by_contra h
  have H := (exact_edge_boundary 6 21037 (by decide)).1 h
  rw [boundary_six] at H
  omega

example : ¬expectedChoosable 6 21038 :=
  (exact_edge_boundary 6 21038 (by decide)).2 (by rw [boundary_six])

example : expectedChoosable 7 363670 := by
  by_contra h
  have H := (exact_edge_boundary 7 363670 (by decide)).1 h
  rw [boundary_seven] at H
  omega

example : ¬expectedChoosable 7 363671 :=
  (exact_edge_boundary 7 363671 (by decide)).2 (by rw [boundary_seven])

end XILONAI.Reviewer

namespace XILONAI.Reviewer
open Lean Elab Command

def auditTheorem (theoremName : Name) : CommandElabM Unit := do
  let axs ← liftCoreM (Lean.collectAxioms theoremName)
  for a in axs do
    let n := a.toString
    unless [ "propext", "Classical.choice", "Quot.sound" ].contains n ||
        (n.splitOn "._native.native_decide.ax_").length == 2 do
      throwError m!"unexpected axiom in {theoremName}: {n}"
  logInfo m!"AUDIT-OK {theoremName} axioms={axs.size}"
  for a in axs do logInfo m!"AUDIT-AXIOM {theoremName} {a.toString}"

run_cmd do
  for theoremName in [`XILONAI.DeficitFocus.graph_optimality_8_1,
      `XILONAI.DeficitFocus.published_conjecture_8_1,`XILONAI.Reviewer.exact_edge_boundary] do
    auditTheorem theoremName

end XILONAI.Reviewer
