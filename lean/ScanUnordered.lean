import ScanBase
import PermStats

namespace XILONAI.FiniteTypeC

def insertRow (r : Row) : List Row → List Row
  | [] => [r]
  | x :: xs => if rowLE r x then r :: x :: xs else x :: insertRow r xs

def sortRows : List Row → List Row
  | [] => []
  | r :: rs => insertRow r (sortRows rs)

private theorem row_total (a b : Row) : rowLE a b ∨ rowLE b a := by
  unfold rowLE
  omega

private theorem row_trans {a b c : Row} (ab : rowLE a b) (bc : rowLE b c) : rowLE a c := by
  unfold rowLE at *
  omega

private theorem insert_perm (r : Row) (l : List Row) : (insertRow r l).Perm (r :: l) := by
  induction l with
  | nil => simp [insertRow]
  | cons a t ih =>
    by_cases h : rowLE r a
    · simp [insertRow,h]
    · simpa [insertRow,h] using (List.Perm.cons a ih).trans (List.Perm.swap r a t)

theorem sort_perm (l : List Row) : (sortRows l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a t ih => exact (insert_perm a (sortRows t)).trans (ih.cons a)

private theorem insert_pairwise (r : Row) (l : List Row) (h : l.Pairwise rowLE) :
    (insertRow r l).Pairwise rowLE := by
  induction l with
  | nil => simp [insertRow]
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    by_cases hr : rowLE r a
    · rw [insertRow,if_pos hr,List.pairwise_cons]
      exact ⟨fun y hy => (List.mem_cons.mp hy).elim (fun he => he ▸ hr)
        (fun hh => row_trans hr (h.1 y hh)), List.pairwise_cons.mpr h⟩
    · rw [insertRow,if_neg hr,List.pairwise_cons]
      refine ⟨fun y hy => ?_,ih h.2⟩
      rcases List.mem_cons.mp ((insert_perm r t).mem_iff.mp hy) with he | ht
      · subst y
        exact (row_total r a).resolve_left hr
      · exact h.1 y ht

theorem sort_pairwise (l : List Row) : (sortRows l).Pairwise rowLE := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih => exact insert_pairwise a (sortRows t) ih

def orient (l : List Row) : List Row :=
  if U l ≤ V l then l else l.map Row.swap

theorem finite_certificate (s j : ℕ) (l : List Row)
    (h₆ : 6≤s) (h₁₇ : s≤17)
    (hn : l.length=s) (hr : ∀ x∈l,x.Valid s)
    (hU : U l≤s) (hV : V l≤s) (hJ : j≤s-max (U l) (V l))
    (hcheck : checkTree s s [] (alphabet s)=true) :
    limit s < scaledScore s j l ∨ exceptions s j (sortRows (orient l))=true := by
  have oriented (p : List Row) (hN : p.length=s) (hR : ∀ x∈p,x.Valid s)
      (hu : U p≤s) (hv : V p≤s) (hO : U p≤V p) (hj : j≤s-max (U p) (V p)) :
      limit s < scaledScore s j p ∨ exceptions s j (sortRows p)=true := by
    have H := sort_perm p
    have hlen : (sortRows p).length=s := H.length_eq.trans hN
    have hvalid : ∀ x∈sortRows p,x.Valid s := fun x hx => hR x (H.mem_iff.mp hx)
    have Q := checkTree_sound s j s [] (sortRows p) (alphabet s) h₆ h₁₇ hlen le_rfl
      (sort_pairwise p) (fun x hx => mem_alphabet s x (hvalid x hx))
      (by simpa only [List.nil_append,U_perm H] using hu)
      (by simpa only [List.nil_append,V_perm H] using hv)
      (by simpa only [List.nil_append,U_perm H,V_perm H] using hO)
      (by simpa only [List.nil_append,U_perm H,V_perm H] using hj) hcheck
    simpa only [List.nil_append,score_perm s j H] using Q
  unfold orient
  split
  · rename_i h
    exact oriented l hn hr hU hV h hJ
  · rename_i h
    have H := oriented (l.map Row.swap) (by simpa using hn)
      (fun r hr' => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr'
        exact (row_swap_valid s q).mpr (hr q hq))
      (by simpa only [U_swap] using hV) (by simpa only [V_swap] using hU)
      (by simpa only [U_swap,V_swap] using le_of_lt (lt_of_not_ge h))
      (by simpa only [U_swap,V_swap,max_comm] using hJ)
    simpa only [score_swap] using H

#print axioms finite_certificate
end XILONAI.FiniteTypeC
