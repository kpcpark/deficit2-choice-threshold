import RelaxedReduction
namespace XILONAI.FiniteTypeC
set_option autoImplicit false

def pairOf (r : Row) : ℕ×ℕ := (r.u,r.v)

def restoreRange (s u v : ℕ) : List ℕ :=
  (List.range (min u v-(u+v-s)+1)).map fun d => u+v-s+d

theorem mem_restoreRange (s : ℕ) (r : Row) (h : r.Valid s) :
    r.g ∈ restoreRange s r.u r.v := by
  have H := h.2.2
  have K : r.g ≤ min r.u r.v := le_min h.1 h.2.1
  unfold restoreRange
  apply List.mem_map.mpr
  exact ⟨r.g-(r.u+r.v-s),List.mem_range.mpr (by omega),by omega⟩

def restoreSearch (s : ℕ) (T : Cache) : List (ℕ×ℕ) → Moment → List Row → Bool
  | [], m, p => checkLeafWith s T 0 m p []
  | (u,v)::q, m, p =>
    (restoreRange s u v).all fun g =>
      let x : Row := ⟨u,v,g⟩
      restoreSearch s T q (step s m x) (x::p)

def restoreProfile (s : ℕ) (uv : List (ℕ×ℕ)) : Bool :=
  restoreSearch s (cache s) uv (moment s []) []

theorem restoreSearch_sound (s j : ℕ) (p l : List Row)
    (hr : ∀ x∈l,x.Valid s) (hO : U (p++l)≤V (p++l))
    (hJ : j≤s-max (U (p++l)) (V (p++l)))
    (hc : restoreSearch s (cache s) (l.map pairOf) (moment s p) p.reverse=true) :
    limit s < scaledScore s j (p++l) ∨ exceptions s j (p++l)=true := by
  induction l generalizing p with
  | nil =>
    simp only [List.append_nil] at *
    rw [List.map_nil,restoreSearch,checkLeafWith_eq,checkWith_eq,checkTree,
      if_neg (not_lt_of_ge hO)] at hc
    simpa only [Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))
  | cons x l ih =>
    have H := mem_restoreRange s x (hr x (by simp))
    rw [List.map_cons,restoreSearch] at hc
    have hh := List.all_eq_true.mp hc x.g H
    change restoreSearch s (cache s) (l.map pairOf) (step s (moment s p) x) (x::p.reverse)=true at hh
    rw [moment_step,←List.reverse_concat] at hh
    have K := ih (p++[x]) (fun y hy => hr y (by simp [hy]))
      (by simpa only [List.append_assoc,List.singleton_append] using hO)
      (by simpa only [List.append_assoc,List.singleton_append] using hJ) hh
    simpa only [List.append_assoc,List.singleton_append] using K

theorem restoreProfile_sound (s j : ℕ) (l : List Row)
    (hr : ∀ x∈l,x.Valid s) (hO : U l≤V l) (hJ : j≤s-max (U l) (V l))
    (hc : restoreProfile s (l.map pairOf)=true) :
    limit s < scaledScore s j l ∨ exceptions s j l=true := by
  simpa only [List.nil_append] using restoreSearch_sound s j [] l hr hO hJ hc
#print axioms restoreProfile_sound
end XILONAI.FiniteTypeC
