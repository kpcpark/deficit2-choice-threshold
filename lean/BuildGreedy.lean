import Limit
import Descendants
import Mathlib.Data.Finset.Max

namespace XILONAI.PositiveSource
open Finset
structure Atom (ι : Type*) where
  tag : Sum ι ℕ
  x : ℝ
  y : ℝ
  hx : 0 ≤ x
  hy : 0 ≤ y

namespace Atom
variable {ι : Type*}
def mass (a : Atom ι) := a.x+a.y

noncomputable def halve (j : ℕ) (a : Atom ι) : Atom ι :=
  ⟨.inr j,a.x/2,a.y/2,by have := a.hx; positivity,by have := a.hy; positivity⟩

theorem tag_halve (j : ℕ) (a : Atom ι) : (halve j a).tag = .inr j := rfl
end Atom

noncomputable section
variable {ι : Type*}
local instance : DecidableEq (Atom ι) := Classical.decEq _

noncomputable def best (I : Finset (Atom ι)) (h : I.Nonempty) : Atom ι :=
  Classical.choose (Finset.exists_max_image I Atom.mass h)

theorem best_in (I : Finset (Atom ι)) (h : I.Nonempty) : best I h ∈ I :=
  (Classical.choose_spec (Finset.exists_max_image I Atom.mass h)).1

theorem best_max (I : Finset (Atom ι)) (h : I.Nonempty) (a : Atom ι) (ha : a ∈ I) :
    a.mass ≤ (best I h).mass :=
  (Classical.choose_spec (Finset.exists_max_image I Atom.mass h)).2 a ha

noncomputable def stages (I : Finset (Atom ι)) (h : I.Nonempty) :
    ℕ → {S : Finset (Atom ι) // S.Nonempty}
  | 0 => ⟨I,h⟩
  | t+1 =>
    let S := stages I h t
    let a := best S.1 S.2
    ⟨insert (a.halve (2*t)) (insert (a.halve (2*t+1)) (S.1.erase a)),
      ⟨_,mem_insert_self _ _⟩⟩

private theorem stage_ids (I : Finset (Atom ι)) (h : I.Nonempty)
    (hI : ∀ a ∈ I, ∀ j, a.tag ≠ .inr j) :
    ∀ t a, a ∈ (stages I h t).1 → ∀ j, a.tag = .inr j → j < 2*t := by
  intro t
  induction t with
  | zero =>
    intro a ha j hj
    exact (hI a ha j hj).elim
  | succ t ih =>
    intro a ha j hj
    change a ∈ insert ((best (stages I h t).1 (stages I h t).2).halve (2*t))
      (insert ((best (stages I h t).1 (stages I h t).2).halve (2*t+1))
        ((stages I h t).1.erase (best (stages I h t).1 (stages I h t).2))) at ha
    rcases (mem_insert.mp ha) with rfl | hh
    · simp [Atom.tag_halve] at hj
      omega
    rcases (mem_insert.mp hh) with rfl | hh
    · simp [Atom.tag_halve] at hj
      omega
    · have H := ih a (mem_of_mem_erase hh) j hj
      omega

noncomputable def buildRun (I : Finset (Atom ι)) (h : I.Nonempty)
    (hI : ∀ a ∈ I, ∀ j, a.tag ≠ .inr j) : XilonGreedy.Run (Atom ι) where
  active t := (stages I h t).1
  mass := Atom.mass
  pick t := best (stages I h t).1 (stages I h t).2
  left t := (best (stages I h t).1 (stages I h t).2).halve (2*t)
  right t := (best (stages I h t).1 (stages I h t).2).halve (2*t+1)
  nonneg a := add_nonneg a.hx a.hy
  selected t := best_in _ _
  maximal t a ha := best_max _ _ _ ha
  freshLeft t ht := by
    have H := stage_ids I h hI t _ ht (2*t) (Atom.tag_halve _ _)
    omega
  freshRight t ht := by
    have H := stage_ids I h hI t _ ht (2*t+1) (Atom.tag_halve _ _)
    omega
  distinct t hh := by
    have H := congrArg Atom.tag hh
    simp only [Atom.tag_halve,Sum.inr.injEq] at H
    omega
  step t := rfl
  halfLeft t := by unfold Atom.halve Atom.mass; simp only; ring
  halfRight t := by unfold Atom.halve Atom.mass; simp only; ring

theorem buildRun_fresh (I : Finset (Atom ι)) (h : I.Nonempty)
    (hI : ∀ a ∈ I, ∀ j, a.tag ≠ .inr j) : (buildRun I h hI).Fresh := by
  intro t k hkt b hb
  by_cases hh : b
  · have ht : (XilonGreedy.Run.child (buildRun I h hI) t b).tag = .inr (2*t) := by
      simp [XilonGreedy.Run.child,hh,buildRun,Atom.tag_halve]
    have H := stage_ids I h hI k _ hb (2*t) ht
    omega
  · have ht : (XilonGreedy.Run.child (buildRun I h hI) t b).tag = .inr (2*t+1) := by
      simp [XilonGreedy.Run.child,hh,buildRun,Atom.tag_halve]
    have H := stage_ids I h hI k _ hb (2*t+1) ht
    omega

#print axioms buildRun_fresh
#print axioms buildRun
end
end XILONAI.PositiveSource
