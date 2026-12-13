import WeightMonotonic
namespace XILONAI.FiniteT
open Finset
set_option autoImplicit false

/-- Exact maximum among products of n integer factors s-d_i
having loss budget at most d, or exactly d when feasible. -/
def maxProduct (s : ℕ) : ℕ → ℕ → ℕ
  | 0, d => if d=0 then 1 else 0
  | n+1, d =>
    ((List.range (min s d+1)).map fun x => (s-x)*maxProduct s n (d-x)).foldr max 0

def avoidedProd (s : ℕ) (l : List ℕ) : ℕ := (l.map (s-·)).prod

theorem upper_avoidedProd (s : ℕ) (l : List ℕ) (h : ∀ a∈l,a≤s) :
    avoidedProd s l≤maxProduct s l.length l.sum := by
  induction l with
  | nil => simp [avoidedProd,maxProduct]
  | cons a l ih =>
    have H := h a (by simp)
    have J := ih (fun x hx => h x (by simp [hx]))
    have K : (s-a)*maxProduct s l.length l.sum≤maxProduct s (l.length+1) (a+l.sum) := by
      conv_rhs => rw [maxProduct]
      have hfold (v : ℕ) (x : List ℕ) (hx : v∈x) : v≤x.foldr max 0 := by
        induction x with
        | nil => simp at hx
        | cons a x IH =>
          rcases List.mem_cons.mp hx with rfl|hx
          · exact le_max_left _ _
          · exact (IH hx).trans (le_max_right _ _)
      apply hfold
      exact List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),by
        rw [show a+l.sum-a=l.sum by omega]⟩
    exact (Nat.mul_le_mul_left _ J).trans K

theorem lower_avoidedProd (s : ℕ) (l : List ℕ) (hp : 0<l.length) (hd : l.sum≤s) :
    (s-l.sum)*s^(l.length-1)≤avoidedProd s l := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    by_cases h : l.length=0
    · have h' : l=[] := List.length_eq_zero_iff.mp h
      subst l
      simp [avoidedProd]
    have hdl : l.sum ≤ s := by simp at hd; omega
    have H := ih (by omega) hdl
    have K : (s-(a+l.sum))*s≤(s-a)*(s-l.sum) := by
      have hh : a+l.sum≤s := by simpa using hd
      generalize l.sum = b at hh hdl ⊢
      zify [hh,show a≤s by omega,hdl]
      nlinarith only [show (0:ℤ)≤(a:ℤ)*(l.sum:ℤ) by positivity]
    have P := (Nat.mul_le_mul_right (s^(l.length-1)) K).trans
      (Nat.mul_le_mul_left (s-a) H |> fun h => by simpa [Nat.mul_assoc] using h)
    simpa [avoidedProd,Nat.mul_assoc,←pow_succ',show l.length-1+1=l.length by omega] using P

theorem avoidance_bounded (s : ℕ) (l : List ℕ) (hp : 0<l.length) (hd : l.sum≤s) :
    (s-l.sum)*s^(l.length-1) ≤ avoidedProd s l ∧
      avoidedProd s l ≤ maxProduct s l.length l.sum := by
  refine ⟨lower_avoidedProd s l hp hd,upper_avoidedProd s l ?_⟩
  intro a ha
  exact (List.le_sum_of_mem ha).trans hd

#print axioms avoidance_bounded
end XILONAI.FiniteT
