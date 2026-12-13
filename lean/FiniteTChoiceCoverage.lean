import FiniteTScan
namespace XILONAI.FiniteT
set_option autoImplicit false

/-- Deterministic reconstruction from actual counts of atoms meeting list 4. -/
def reconstruct (s : ℕ) (x : Array ℕ) (f : ℕ → ℕ) :
    List ℕ → ℕ → Array ℕ → ℕ × Array ℕ
  | [], used, z => (s-used-f 8,z.set! 8 (f 8))
  | k::ks, used, z =>
      reconstruct s x f ks (used+f k)
        ((z.set! k ((x[k]?.getD 0)-f k)).set! (k+8) (f k))

theorem reconstruct_mem (s : ℕ) (x : Array ℕ) (f : ℕ → ℕ)
    (ks : List ℕ) (used : ℕ) (z : Array ℕ)
    (hf : ∀ k∈ks, f k≤x[k]?.getD 0)
    (hbudget : used+(ks.map f).sum+f 8≤s) :
    reconstruct s x f ks used z ∈ choices s x ks used z := by
  induction ks generalizing used z with
  | nil =>
    simp only [reconstruct, choices]
    apply List.mem_map.mpr
    refine ⟨f 8, List.mem_range.mpr ?_, rfl⟩
    simp at hbudget
    omega
  | cons k ks ih =>
    simp only [reconstruct, choices]
    apply List.mem_flatMap.mpr
    refine ⟨f k, List.mem_range.mpr ?_, ?_⟩
    · have hfx := hf k (by simp)
      have hb : f k≤s-used := by
        simp only [List.map_cons,List.sum_cons] at hbudget
        omega
      exact Nat.lt_succ_of_le (le_min hfx hb)
    · apply ih
      · intro l hl
        exact hf l (by simp [hl])
      · simp only [List.map_cons,List.sum_cons] at hbudget
        omega

theorem reconstruct_remaining (s : ℕ) (x : Array ℕ) (f : ℕ → ℕ)
    (ks : List ℕ) (used : ℕ) (z : Array ℕ) :
    (reconstruct s x f ks used z).1 = s-(used+(ks.map f).sum+f 8) := by
  induction ks generalizing used z with
  | nil => simp only [reconstruct, List.map_nil,List.sum_nil,Nat.add_zero]; omega
  | cons k ks ih =>
    simp only [reconstruct,ih,List.map_cons,List.sum_cons]
    omega

#print axioms reconstruct_mem
#print axioms reconstruct_remaining
end XILONAI.FiniteT
