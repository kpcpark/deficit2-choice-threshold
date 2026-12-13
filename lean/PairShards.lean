import PairSearch

namespace XILONAI.FiniteTypeC
set_option autoImplicit false

def zeroRow : Row := ⟨0,0,0⟩

/-- Verify one layer of the zero-prefix spine, skipping its next zero edge. -/
def pairChunkCore (s : ℕ) (allowed : List (List (ℕ×ℕ))) (Q : ℤ)
    (T : Cache) (tab : Array (Array (List Row))) (n : ℕ) (m : Moment) (p : List Row) : Bool :=
  if (p.head?.map Row.u).getD 0 * (n+1) > s-m.a then true else
  if m.len≥3 && decide (Q < pairLower s (n+1) ((p.head?.map Row.u).getD 0) T m) then true else
    (after p (budgetPool tab ((s-m.a)/(n+1)) (s-m.b))).all fun x =>
      if x=zeroRow then true
      else pairDFS s allowed Q T tab n (step s m x) (x::p)

theorem pairChunkCore_join (s : ℕ) (allowed : List (List (ℕ×ℕ))) (Q : ℤ)
    (T : Cache) (tab : Array (Array (List Row))) (n : ℕ) (m : Moment) (p : List Row)
    (hc : pairChunkCore s allowed Q T tab n m p=true)
    (hz : pairDFS s allowed Q T tab n (step s m zeroRow) (zeroRow::p)=true) :
    pairDFS s allowed Q T tab (n+1) m p=true := by
  unfold pairChunkCore at hc
  rw [pairDFS]
  split <;> rename_i H
  · rfl
  · rw [if_neg H] at hc
    split <;> rename_i J
    · rfl
    · rw [if_neg J] at hc
      apply List.all_eq_true.mpr
      intro x hx
      by_cases h : x=zeroRow
      · simpa only [h] using hz
      · simpa only [if_neg h] using List.all_eq_true.mp hc x hx

def zeroPrefix (k : ℕ) : List Row := List.replicate k zeroRow

theorem zeroPrefix_snoc (k : ℕ) : zeroPrefix k ++ [zeroRow] = zeroPrefix (k+1) := by
  unfold zeroPrefix
  rw [List.replicate_add]
  rfl

theorem zeroPrefix_cons (k : ℕ) : zeroRow::zeroPrefix k = zeroPrefix (k+1) := by
  unfold zeroPrefix
  rw [List.replicate_succ]

def checkPairChunk (s : ℕ) (allowed : List (List (ℕ×ℕ))) (k : ℕ) : Bool :=
  if k<s then
    pairChunkCore s allowed (pairThreshold s) (cache s) (pairTab s)
      (s-k-1) (moment s (zeroPrefix k)) (zeroPrefix k)
  else
    pairDFS s allowed (pairThreshold s) (cache s) (pairTab s) 0
      (moment s (zeroPrefix s)) (zeroPrefix s)

theorem checkPairs_of_chunks (s : ℕ) (allowed : List (List (ℕ×ℕ)))
    (h : ∀ k≤s,checkPairChunk s allowed k=true) :
    checkPairs s allowed=true := by
  suffices H : ∀ r k, k+r=s →
      pairDFS s allowed (pairThreshold s) (cache s) (pairTab s) r
        (moment s (zeroPrefix k)) (zeroPrefix k)=true from H s 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk
    have e : k=s := by omega
    subst k
    simpa only [checkPairChunk,if_neg (Nat.lt_irrefl s)] using h s le_rfl
  | succ n ih =>
    intro k hk
    apply pairChunkCore_join
    · have hlt : k<s := by omega
      have hh := h k hlt.le
      simpa only [checkPairChunk,if_pos hlt,show s-k-1=n by omega] using hh
    · rw [moment_step,zeroPrefix_snoc,zeroPrefix_cons]
      exact ih (k+1) (by omega)

#print axioms checkPairs_of_chunks
end XILONAI.FiniteTypeC
