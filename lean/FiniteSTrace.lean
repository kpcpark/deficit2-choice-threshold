import FiniteSFast
namespace XILONAI.FiniteS
set_option autoImplicit false

def banTail (k : ℕ) (ks : List ℕ) (banned : ℕ) : ℕ :=
  ks.foldl (fun b m => if k|||m=31 then b ||| 2^m else b) banned

/-- Semantic trace: a recorded multiplicity follows exactly one scanner path. -/
inductive Trace : List ℕ → Array ℕ → Array ℕ → ℕ → Array ℕ → Prop
  | done (left z : Array ℕ) (b : ℕ) : Trace [] left z b (finish left z)
  | skip (k : ℕ) (ks : List ℕ) (left z : Array ℕ) (b : ℕ) (result : Array ℕ) :
      Trace ks left z b result → Trace (k::ks) left z b result
  | take (k n : ℕ) (ks : List ℕ) (left z : Array ℕ) (b : ℕ) (result : Array ℕ) :
      b.testBit k=false → 0<n → n≤capacity k left →
      Trace ks (consume k n left) (z.set! k n) (banTail k ks b) result →
      Trace (k::ks) left z b result

theorem scan_sound (q : Array ℕ → Bool) {ks : List ℕ} {left z : Array ℕ}
    {b : ℕ} {result : Array ℕ} (ht : Trace ks left z b result)
    (h : scan q ks left z b = true) : q result = true := by
  induction ht with
  | done => exact h
  | skip k ks left z b result _ ih =>
    cases hk : b.testBit k
    · simp only [scan,hk,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
      exact ih h.1
    · simp only [scan,hk,if_true] at h
      exact ih h
  | take k n ks left z b result hk hn hc _ ih =>
    simp only [scan,hk,Bool.false_eq_true,if_false,Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨_,H⟩ := h
    have HN := H (n-1) (List.mem_range.mpr (by omega))
    apply ih
    simpa only [Nat.sub_add_cancel (by omega : 1≤n),banTail] using HN

theorem scan_score_sound (s : ℕ) (h : thresholdCheck s = true) (z : Array ℕ)
    (ht : Trace nonsingles (Array.replicate 5 s) (Array.replicate 32 0) 0 z) :
    XILONAI.Energy.canonical s < XILONAI.FiniteT.evalTerms s s z terms :=
  of_decide_eq_true (scan_sound _ ht h)

#print axioms scan_sound
#print axioms scan_score_sound
end XILONAI.FiniteS
