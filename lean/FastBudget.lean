import FastLeaf

namespace XILONAI.FiniteTypeC
set_option autoImplicit false

def eligible (pool : List Row) (a b : ℕ) : List Row :=
  pool.filter fun x => decide (x.u≤a ∧ x.v≤b)

def budgetTab (s : ℕ) : Array (Array (List Row)) :=
  let p := alphabet s
  Array.ofFn (n := s+1) fun a => Array.ofFn (n := s+1) fun b => eligible p a b

def budgetPool (t : Array (Array (List Row))) (a b : ℕ) : List Row :=
  (t[a]?.getD #[])[b]?.getD []

theorem budgetPool_eq (s a b : ℕ) (ha : a≤s) (hb : b≤s) :
    budgetPool (budgetTab s) a b = eligible (alphabet s) a b := by
  have ra : a<s+1 := by omega
  have rb : b<s+1 := by omega
  simp [budgetPool,budgetTab,ra,rb]

def budgetDFS (s : ℕ) (T : Cache) (tab : Array (Array (List Row))) :
    ℕ → Moment → List Row → Bool
  | 0, m, p =>
    if m.b < m.a ∨ limit s < leafBound s T m then true else
      (List.range (s-max m.a m.b+1)).all fun j =>
        decide (limit s < scoreWith s j m) || exceptions s j p.reverse
  | n+1, m, p =>
    if m.len≥3 && decide (limit s < lowerWith s (n+1) T m) then true else
      (budgetPool tab (s-m.a) (s-m.b)).all fun x =>
        if p.head?.all (fun y => decide (rowLE y x)) then
          budgetDFS s T tab n (step s m x) (x::p)
        else true

def checkBudget (s : ℕ) : Bool :=
  budgetDFS s (cache s) (budgetTab s) s (moment s []) []

theorem budgetDFS_sound (s j r : ℕ) (p l : List Row) (h₆ : 6≤s) (h₁₇ : s≤17)
    (hr : l.length=r) (hrs : r≤s)
    (hP : l.Pairwise rowLE) (hfirst : ∀ x∈l, p.reverse.head?.all (fun y => decide (rowLE y x))=true)
    (hvalid : ∀ x∈l,x.Valid s)
    (hu : U (p++l)≤s) (hv : V (p++l)≤s) (ho : U (p++l)≤V (p++l))
    (hj : j≤s-max (U (p++l)) (V (p++l)))
    (hc : budgetDFS s (cache s) (budgetTab s) r (moment s p) p.reverse=true) :
    limit s < scaledScore s j (p++l) ∨ exceptions s j (p++l)=true := by
  induction r generalizing p l with
  | zero =>
    have h : l=[] := List.length_eq_zero_iff.mp hr
    subst l
    simp only [List.append_nil] at *
    have H : checkLeafWith s (cache s) 0 (moment s p) p.reverse [] = true := hc
    rw [checkLeafWith_eq,checkWith_eq,checkTree,if_neg (not_lt_of_ge ho)] at H
    simpa only [Bool.or_eq_true,decide_eq_true_eq] using List.all_eq_true.mp H j (List.mem_range.mpr (by omega))
  | succ n ih =>
    rw [budgetDFS,lowerWith_eq] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      refine .inl (prune_fast_sound s j p l h₆ h₁₇ (by omega) (by omega) hu hv hj _ ?_)
      simpa only [hr] using h.2
    · cases l with
      | nil => simp at hr
      | cons x l =>
        have ha : U p+x.u≤s := by
          rw [U_app,show U (x::l)=x.u+U l by rfl] at hu
          omega
        have hb : V p+x.v≤s := by
          rw [V_app,show V (x::l)=x.v+V l by rfl] at hv
          omega
        have hmem : x ∈ budgetPool (budgetTab s) (s-U p) (s-V p) := by
          rw [budgetPool_eq s _ _ (by omega) (by omega)]
          exact List.mem_filter.mpr ⟨mem_alphabet _ _ (hvalid _ (by simp)),decide_eq_true (by omega)⟩
        have hh := List.all_eq_true.mp hc x hmem
        rw [if_pos (hfirst x (by simp)),moment_step,←List.reverse_concat] at hh
        obtain ⟨hp,hq⟩ := List.pairwise_cons.mp hP
        have H := ih (p++[x]) l (by simpa using hr) (by omega) hq
          (by intro y hy; rw [List.reverse_concat]; exact decide_eq_true (hp y hy))
          (fun y hy => hvalid y (by simp [hy]))
          (by simpa only [List.append_assoc,List.singleton_append] using hu)
          (by simpa only [List.append_assoc,List.singleton_append] using hv)
          (by simpa only [List.append_assoc,List.singleton_append] using ho)
          (by simpa only [List.append_assoc,List.singleton_append] using hj) hh
        simpa only [List.append_assoc,List.singleton_append] using H

theorem budget_certificate (s j : ℕ) (l : List Row)
    (h₆ : 6≤s) (h₁₇ : s≤17)
    (hn : l.length=s) (hr : ∀ x∈l,x.Valid s)
    (hU : U l≤s) (hV : V l≤s) (hJ : j≤s-max (U l) (V l))
    (hcheck : checkBudget s=true) :
    limit s < scaledScore s j l ∨ exceptions s j (sortRows (orient l))=true := by
  have oriented (p : List Row) (hN : p.length=s) (hR : ∀ x∈p,x.Valid s)
      (hu : U p≤s) (hv : V p≤s) (hO : U p≤V p) (hj : j≤s-max (U p) (V p)) :
      limit s < scaledScore s j p ∨ exceptions s j (sortRows p)=true := by
    have H := sort_perm p
    have hlen : (sortRows p).length=s := H.length_eq.trans hN
    have hvalid : ∀ x∈sortRows p,x.Valid s := fun x hx => hR x (H.mem_iff.mp hx)
    have Q := budgetDFS_sound s j s [] (sortRows p) h₆ h₁₇ hlen le_rfl
      (sort_pairwise p) (by simp [Option.all]) hvalid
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

#print axioms budgetDFS_sound
#print axioms budget_certificate
end XILONAI.FiniteTypeC
