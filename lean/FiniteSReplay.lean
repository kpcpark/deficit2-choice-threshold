import FiniteSTrace
namespace XILONAI.FiniteS
set_option autoImplicit false

def replay (u : ℕ → ℕ) : List ℕ → Array ℕ → Array ℕ → Array ℕ
  | [], left,z => finish left z
  | k::ks,left,z =>
    if u k=0 then replay u ks left z
    else replay u ks (consume k (u k) left) (z.set! k (u k))

theorem banTail_bit (k : ℕ) (ks : List ℕ) (b j : ℕ) :
    (banTail k ks b).testBit j = (b.testBit j || (ks.any fun m => (k|||m == 31) && (m == j))) := by
  induction ks generalizing b with
  | nil => simp [banTail]
  | cons m ms ih =>
    unfold banTail
    simp only [List.foldl_cons]
    change (banTail k ms (if k|||m=31 then b|||2^m else b)).testBit j = _
    rw [ih]
    simp only [List.any_cons]
    by_cases hm : k|||m=31
    · have hT : (k|||m == 31)=true := beq_iff_eq.mpr hm
      rw [if_pos hm,hT,Nat.testBit_or,Nat.testBit_two_pow]
      by_cases hj : m=j
      · have hb : (m == j)=true := beq_iff_eq.mpr hj
        have hd : decide (m=j)=true := decide_eq_true hj
        rw [hb,hd]
        simp
      · have hb : (m == j)=false := beq_eq_false_iff_ne.mpr hj
        have hd : decide (m=j)=false := decide_eq_false hj
        rw [hb,hd]
        simp
    · have hF : (k|||m == 31)=false := beq_eq_false_iff_ne.mpr hm
      simp [hm,hF]


theorem consume_size (k n : ℕ) (left : Array ℕ) :
    (consume k n left).size = left.size := by
  let f := fun (arr : Array ℕ) (i : ℕ) =>
    if k.testBit i then arr.set! i (left[i]?.getD 0-n) else arr
  have H (l : List ℕ) (z : Array ℕ) : (l.foldl f z).size=z.size := by
    induction l generalizing z with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons,ih]
      simp only [f]
      split <;> simp [Array.size_set!]
  exact H _ _

theorem consume_lookup (k n : ℕ) (left : Array ℕ) (hl : left.size=5) (i : Fin 5) :
    (consume k n left)[i.val]?.getD 0 =
      if k.testBit i.val then left[i.val]?.getD 0-n else left[i.val]?.getD 0 := by
  let f := fun (arr : Array ℕ) (j : ℕ) =>
    if k.testBit j then arr.set! j (left[j]?.getD 0-n) else arr
  have step (z : Array ℕ) (sz : z.size=5) (j : ℕ) :
      (f z j)[i.val]?.getD 0 =
      if j=i.val && k.testBit j then left[j]?.getD 0-n else z[i.val]?.getD 0 := by
    by_cases h : j=i.val
    · subst j
      have hi : i.val<z.size := by rw [sz]; exact i.isLt
      by_cases hj : k.testBit i.val <;>
        simp [f,hj,Array.set!_eq_setIfInBounds,hi]
    · by_cases hj : k.testBit j <;> simp [f,h,hj,Array.set!_eq_setIfInBounds]
  have H (l : List ℕ) (z : Array ℕ) (sz : z.size=5) :
      (l.foldl f z)[i.val]?.getD 0 =
        if i.val∈l ∧ k.testBit i.val=true then left[i.val]?.getD 0-n else z[i.val]?.getD 0 := by
    induction l generalizing z with
    | nil => simp
    | cons j l ih =>
      rw [List.foldl_cons,ih]
      · rw [step z sz j]
        by_cases e : j=i.val
        · subst j; by_cases h : k.testBit i.val <;> simp [h]
        · simp [e,Ne.symm e]
      · simp only [f]
        split <;> simp [Array.size_set!,sz]
  unfold consume
  simpa [f,List.mem_range,i.isLt] using H (List.range 5) left hl

theorem capacity_ge (k a : ℕ) (left : Array ℕ)
    (hbit : ∃ i : Fin 5,k.testBit i.val=true)
    (h : ∀ i : Fin 5,k.testBit i.val=true → a≤left[i.val]?.getD 0) :
    a≤capacity k left := by
  have seed : a≤left[0]?.getD 0 + left[1]?.getD 0 + left[2]?.getD 0 + left[3]?.getD 0 + left[4]?.getD 0 := by
    obtain ⟨i,hi⟩ := hbit
    have H := h i hi
    fin_cases i <;> dsimp at H <;> omega
  have step (l : List ℕ) (x : ℕ) (hx : a≤x) (hl : ∀ i∈l,i<5) :
      a≤l.foldl (fun m i => if k.testBit i then min m (left[i]?.getD 0) else m) x := by
    induction l generalizing x with
    | nil => exact hx
    | cons j l ih =>
      rw [List.foldl_cons]
      apply ih _ _ (fun i hi => hl i (by simp [hi]))
      split
      · exact le_min hx (h ⟨j,hl j (by simp)⟩ (by assumption))
      · exact hx
  exact step _ _ seed (fun i hi => List.mem_range.mp hi)

theorem replay_trace (u : ℕ → ℕ) (ks : List ℕ) (left z : Array ℕ) (b : ℕ)
    (hkeys : ∀ k∈ks, ∃ i : Fin 5,k.testBit i.val=true)
    (hcompat : ∀ i∈ks,∀ j∈ks, u i≠0 → u j≠0 → i|||j≠31)
    (hb : ∀ j∈ks,u j≠0 → b.testBit j=false)
    (hcapacity : ∀ i : Fin 5,
      ((ks.filter (fun k => k.testBit i.val)).map u).sum ≤ left[i.val]?.getD 0)
    (hleft : left.size=5) :
    Trace ks left z b (replay u ks left z) := by
  induction ks generalizing left z b with
  | nil => exact Trace.done ..
  | cons k ks ih =>
    have compat' : ∀ i∈ks,∀ j∈ks, u i≠0 → u j≠0 → i|||j≠31 :=
      fun i hi j hj => hcompat i (by simp [hi]) j (by simp [hj])
    have keys' : ∀ j∈ks,∃ i : Fin 5,j.testBit i.val=true := fun j hj => hkeys j (by simp [hj])
    by_cases h0 : u k=0
    · rw [replay,if_pos h0]
      apply Trace.skip
      apply ih _ _ _ keys' compat' (fun j hj => hb j (by simp [hj])) _ hleft
      intro i
      cases hi : k.testBit i.val <;> simpa [List.filter_cons,hi,h0] using hcapacity i
    · rw [replay,if_neg h0]
      have hcap (i : Fin 5) : k.testBit i.val=true → u k≤left[i.val]?.getD 0 := by
        intro h
        have H := hcapacity i
        simp only [List.filter_cons,h,if_true,List.map_cons,List.sum_cons] at H
        omega
      have hne : 0<u k := Nat.pos_of_ne_zero h0
      apply Trace.take k (u k) ks left z b _ (hb k (by simp) h0) hne
      · exact capacity_ge k (u k) left (hkeys k (by simp)) hcap
      · apply ih _ _ _ keys' compat'
        · intro j hj hj0
          rw [banTail_bit,hb j (by simp [hj]) hj0,Bool.false_or,List.any_eq_false]
          intro m hm
          by_cases h : m=j
          · subst m
            simp [hcompat k (by simp) j (by simp [hj]) h0 hj0]
          · simp [h]
        · intro i
          rw [consume_lookup k (u k) left hleft i]
          have H := hcapacity i
          by_cases h : k.testBit i.val
          · simp only [h,if_true,List.filter_cons,List.map_cons,List.sum_cons] at H ⊢
            omega
          · simp only [h,Bool.false_eq_true,if_false,List.filter_cons] at H ⊢
            exact H
        · rw [consume_size,hleft]

#print axioms replay_trace
end XILONAI.FiniteS
