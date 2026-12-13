import ProfileEval

namespace XILONAI.LowCollision

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rowLE (a b : Row) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
instance (a b : Row) : Decidable (rowLE a b) := by unfold rowLE; infer_instance

theorem rowLE_total (a b : Row) : rowLE a b ∨ rowLE b a := by
  unfold rowLE
  omega

theorem rowLE_trans {a b c : Row} (h : rowLE a b) (h' : rowLE b c) : rowLE a c := by
  unfold rowLE at *
  omega

private theorem insertRow_perm (r : Row) (l : List Row) :
    (insertRow r l).Perm (r :: l) := by
  induction l with
  | nil => simp [insertRow]
  | cons a t ih =>
    by_cases h : rowLE r a
    · simp [insertRow, rowLE] at h ⊢
      simp [h]
    · have h' := h
      unfold rowLE at h'
      simpa [insertRow, h'] using (List.Perm.cons a ih).trans (List.Perm.swap r a t)

theorem sorted_perm (l : List Row) : (sorted l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a t ih => exact (insertRow_perm a (sorted t)).trans (ih.cons a)

private theorem insertRow_pairwise (r : Row) (l : List Row) (h : l.Pairwise rowLE) :
    (insertRow r l).Pairwise rowLE := by
  induction l with
  | nil => simp [insertRow]
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    by_cases hr : rowLE r a
    · have hr' := hr
      unfold rowLE at hr'
      rw [insertRow, if_pos (decide_eq_true hr'), List.pairwise_cons]
      exact ⟨fun y hy => (List.mem_cons.mp hy).elim (fun he => he ▸ hr)
        (fun hh => rowLE_trans hr (h.1 y hh)), List.pairwise_cons.mpr h⟩
    · have hr' := hr
      unfold rowLE at hr'
      rw [insertRow, if_neg (by simp [hr']), List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih h.2⟩
      rcases List.mem_cons.mp ((insertRow_perm r t).mem_iff.mp hy) with he | ht
      · subst y
        exact (rowLE_total r a).resolve_left hr
      · exact h.1 y ht

theorem sorted_pairwise (l : List Row) : (sorted l).Pairwise rowLE := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih => exact insertRow_pairwise a (sorted t) ih

def rowCost (r : Row) := c2 r.1 + c2 r.2
def rowEnergy (l : List Row) := (l.map rowCost).sum

def alphabet : List Row :=
  (List.range 4).flatMap fun u => (List.range 4).filterMap fun v =>
    if (u,v) ≠ (1,1) ∧ rowCost (u,v) ≤ 3 then some (u,v) else none

theorem mem_alphabet (r : Row) (h1 : r.1 ≤ 3) (h2 : r.2 ≤ 3)
    (hne : r ≠ (1,1)) (h : rowCost r ≤ 3) : r ∈ alphabet := by
  rcases r with ⟨u,v⟩
  apply List.mem_flatMap.mpr
  refine ⟨u, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ⟨v,
    List.mem_range.mpr (by omega), ?_⟩⟩
  simp [hne,h]

def gen : Nat → Nat → List Row → List (List Row)
  | 0, _, _ => [[]]
  | n+1, fuel, chars => [] :: chars.flatMap (fun x =>
      if rowCost x ≤ fuel then
        (gen n (fuel-rowCost x) (chars.filter (fun y => decide (rowLE x y)))).map (x :: ·)
      else [])

theorem mem_gen (n fuel : Nat) (chars : List Row) (r : List Row)
    (hlen : r.length ≤ n) (hCost : rowEnergy r ≤ fuel)
    (hs : r.Pairwise rowLE) (hm : ∀ x ∈ r, x ∈ chars) :
    r ∈ gen n fuel chars := by
  induction n generalizing fuel chars r with
  | zero =>
    have : r = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, gen]
  | succ n ih =>
    cases r with
    | nil => simp [gen]
    | cons x t =>
      simp only [gen, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap]
      refine ⟨x, hm x (by simp), ?_⟩
      have hh : rowEnergy (x::t) = rowCost x + rowEnergy t := by simp [rowEnergy]
      have hx : rowCost x ≤ fuel := by omega
      rw [if_pos hx]
      apply List.mem_map.mpr
      refine ⟨t, ih (fuel-rowCost x) _ t (by simpa using hlen) (by omega)
        (List.pairwise_cons.mp hs).2 ?_, rfl⟩
      intro y hy
      exact List.mem_filter.mpr ⟨hm y (by simp [hy]),
        decide_eq_true ((List.pairwise_cons.mp hs).1 y hy)⟩

def rowSum (f : Row → Nat) (r : List Row) : Nat := (r.map f).sum

def direct (r : List Row) : Option Case :=
  let u := rowSum Prod.fst r
  let v := rowSum Prod.snd r
  let k := r.length
  let d := k-u
  let e := k-v
  if u ≤ k ∧ v ≤ k ∧ e ≤ d ∧ c2 d + c2 e + rowEnergy r ≤ 3 then
    some (d,e,r)
  else none

def directCases : List Case := (gen 8 3 alphabet).filterMap direct

theorem direct_subset : directCases.all (fun z => allCases.contains z) = true := by decide +kernel
theorem inventory_subset : allCases.all (fun z => directCases.contains z) = true := by decide +kernel

theorem complete_inventory (r : List Row) (d e : Nat)
    (hlen : r.length ≤ 8) (hbal₁ : rowSum Prod.fst r + d = r.length)
    (hbal₂ : rowSum Prod.snd r + e = r.length) (hde : e ≤ d)
    (hH : c2 d + c2 e + rowEnergy r ≤ 3)
    (hrows : ∀ x ∈ r, x.1 ≤ 3 ∧ x.2 ≤ 3 ∧ x ≠ (1,1)) :
    (d,e,sorted r) ∈ allCases := by
  have hp := sorted_perm r
  have hlen' := hp.length_eq
  have hu : rowSum Prod.fst (sorted r) = rowSum Prod.fst r :=
    (hp.map Prod.fst).sum_eq
  have hv : rowSum Prod.snd (sorted r) = rowSum Prod.snd r :=
    (hp.map Prod.snd).sum_eq
  have hcost : rowEnergy (sorted r) = rowEnergy r := (hp.map rowCost).sum_eq
  have hmem : sorted r ∈ gen 8 3 alphabet := by
    refine mem_gen 8 3 alphabet _ (by omega) (by omega) (sorted_pairwise r) ?_
    intro x h
    obtain ⟨h1,h2,hne⟩ := hrows x (hp.mem_iff.mp h)
    have hle : rowCost x ≤ rowEnergy (sorted r) := by
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨x,h,rfl⟩)
    exact mem_alphabet x h1 h2 hne (by omega)
  have hz : (d,e,sorted r) ∈ directCases := by
    apply List.mem_filterMap.mpr
    refine ⟨sorted r,hmem,?_⟩
    simp [direct, hu, hv, hlen', hcost, hde, hH,
      show rowSum Prod.fst r ≤ r.length by omega,
      show rowSum Prod.snd r ≤ r.length by omega,
      show r.length - rowSum Prod.fst r = d by omega,
      show r.length - rowSum Prod.snd r = e by omega]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp direct_subset _ hz)

#print axioms direct_subset
#print axioms inventory_subset
#print axioms complete_inventory

end XILONAI.LowCollision
