import FastTree
namespace XILONAI.FiniteTypeC
set_option autoImplicit false

def leafBound (s : ℕ) (T : Cache) (m : Moment) : ℤ :=
  (s:ℤ)^(m.len+2)-(s:ℤ)*m.a*m.pa-(s:ℤ)*m.b*m.pd+
    query s (floorF s) T.ext m.a m.b*m.neutral+(s:ℤ)*m.mixed

theorem leafBound_sound (s j : ℕ) (p : List Row) (hj : j≤s-max (U p) (V p)) :
    leafBound s (cache s) (moment s p) ≤ scoreWith s j (moment s p) := by
  simp only [leafBound,scoreWith,cache,moment,query_table]
  have H := floorF_sound s (U p) (V p) (U p) (V p) j le_rfl le_rfl hj
  have K := mul_le_mul_of_nonneg_right H (by positivity : 0≤(N s p:ℤ))
  linarith only [K]

/-- At leaves above the threshold, one exact lower bound replaces the
loop over every possible size of the exterior intersection. -/
def checkLeafWith (s : ℕ) (T : Cache) : ℕ → Moment → List Row → List Row → Bool
  | 0, m, p, _ =>
    if m.b < m.a ∨ limit s < leafBound s T m then true else
      (List.range (s-max m.a m.b+1)).all fun j =>
        decide (limit s < scoreWith s j m) || exceptions s j p.reverse
  | n+1, m, p, pool =>
    if m.len≥3 && decide (limit s < lowerWith s (n+1) T m) then true else
      pool.all fun x =>
        if m.a+x.u>s || m.b+x.v>s then true else
          checkLeafWith s T n (step s m x) (x::p) (pool.filter (fun y => decide (rowLE x y)))

theorem checkLeafWith_eq (s r : ℕ) (p pool : List Row) :
    checkLeafWith s (cache s) r (moment s p) p.reverse pool =
      checkWith s (cache s) r (moment s p) p.reverse pool := by
  induction r generalizing p pool with
  | zero =>
    rw [checkLeafWith,checkWith]
    by_cases H : V p < U p
    · simp [moment,H]
    · simp only [show (moment s p).a=U p from rfl,show (moment s p).b=V p from rfl,H,false_or,if_false]
      split
      · rename_i h
        symm
        apply List.all_eq_true.mpr
        intro j hj
        have K := leafBound_sound s j p (by have := List.mem_range.mp hj; omega)
        simp only [Bool.or_eq_true,decide_eq_true_eq]
        exact .inl (h.trans_le K)
      · rfl
  | succ n ih =>
    rw [checkLeafWith,checkWith]
    split
    · rfl
    · apply congrArg (List.all pool)
      funext x
      split
      · rfl
      · rw [moment_step,←List.reverse_concat,ih]

def checkCachedLeaf (s : ℕ) : Bool :=
  checkLeafWith s (cache s) s (moment s []) [] (alphabet s)

theorem checkCachedLeaf_eq (s : ℕ) : checkCachedLeaf s = checkTree s s [] (alphabet s) :=
  (checkLeafWith_eq s s [] (alphabet s)).trans (checkCached_eq s)

#print axioms checkCachedLeaf_eq
end XILONAI.FiniteTypeC
