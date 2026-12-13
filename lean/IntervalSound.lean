import CellSound

namespace XilonLocal
open Finset
open XilonExp (D)

def intervalChecks (l u : ℚ) (v : ℤ) : Prop :=
  ∀ k : Fin 16, cellChecks l u (k.val : ℤ) ((k.val : ℤ)+1) 32 v

instance (l u : ℚ) (v : ℤ) : Decidable (intervalChecks l u v) := by
  unfold intervalChecks
  infer_instance

private theorem covers (r : ℝ) (n : ℕ) (h₀ : 0 ≤ r) (h₁ : r ≤ (n:ℝ)/32) (hn : 0 < n) :
    ∃ k < n, (k:ℝ)/32 ≤ r ∧ r ≤ ((k:ℝ)+1)/32 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨0,by decide,by simpa using h₀,by simpa using h₁⟩
    | succ k =>
      by_cases h : r ≤ ((k+1:ℕ):ℝ)/32
      · obtain ⟨i,hi,hl,hr⟩ := ih h (Nat.succ_pos k)
        exact ⟨i,hi.trans (Nat.lt_succ_self _),hl,hr⟩
      · refine ⟨k+1, Nat.lt_succ_self _,(le_of_not_ge h),?_⟩
        simpa [Nat.cast_succ] using h₁

variable {ι : Type*} [DecidableEq ι]

theorem interval_sound (R : XilonGreedy.Run ι) (x y : ι → ℝ)
    (a b : ℝ) (t : ℕ) {l u : ℚ} {r : ℝ} (v : ℤ)
    (hL : (0 : ℝ) ≤ (l : ℝ)) (hLm : (l : ℝ) ≤ R.peak t)
    (hmU : R.peak t ≤ (u : ℝ)) (hU : (u : ℝ) < 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1/2)
    (ha₀ : (16 : ℝ)/25 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (16 : ℝ)/25 ≤ b) (hb₁ : b ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : (∑ i ∈ R.active t, x i) = a) (hys : (∑ i ∈ R.active t, y i) = b)
    (hα : x (R.pick t) = R.peak t*r) (hβ : y (R.pick t) = R.peak t*(1-r))
    (hxl : x (R.left t) = x (R.pick t)/2)
    (hxr : x (R.right t) = x (R.pick t)/2)
    (hyl : y (R.left t) = y (R.pick t)/2)
    (hyr : y (R.right t) = y (R.pick t)/2)
    (hchecks : intervalChecks l u v) :
    (R.peak t)^2*((v : ℝ)/(4*(D : ℝ))) ≤ weightAt R x y a b t-weightAt R x y a b (t+1) := by
  obtain ⟨k,hk,hlo,hhi⟩ := covers r 16 hr₀ (by norm_num; linarith) (by decide)
  have hk' : (k : ℤ)+1 ≤ 32 := by omega
  exact one_cell_sound R x y a b t (k:ℤ) ((k:ℤ)+1) 32 v
    hL hLm hmU hU (by decide) (by positivity) hk'
    (by simpa using hlo) (by simpa using hhi) ha₀ ha₁ hb₀ hb₁ hx hy hxy hxs hys hα hβ
    hxl hxr hyl hyr (hchecks ⟨k,hk⟩)

/-- Strict positive bound for every mass interval [0,3/4], all 16 ratio bins.
    This exact arithmetic replay uses the Lean evaluator. -/
theorem global_check : intervalChecks 0 (3/4) 203695 := by native_decide

#print axioms interval_sound
#print axioms global_check
end XilonLocal
