import BalancedTable

namespace XILONAI.FiniteTypeC

def rowLE (a b : Row) : Prop :=
  a.u < b.u ∨ (a.u=b.u ∧ (a.v < b.v ∨ (a.v=b.v ∧ a.g≤b.g)))
instance (a b : Row) : Decidable (rowLE a b) := by unfold rowLE; infer_instance

def alphabet (s : ℕ) : List Row :=
  (List.range (s+1)).flatMap fun u =>
    (List.range (s+1)).flatMap fun v =>
      (List.range (min u v+1)).filterMap fun g =>
        if u+v-g≤s then some ⟨u,v,g⟩ else none

theorem mem_alphabet (s : ℕ) (x : Row) (h : x.Valid s) : x∈alphabet s := by
  rcases x with ⟨u,v,g⟩
  change g≤u ∧ g≤v ∧ u+v-g≤s at h
  rcases h with ⟨h₁,h₂,h₃⟩
  apply List.mem_flatMap.mpr
  refine ⟨u,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨v,List.mem_range.mpr (by omega),
    List.mem_filterMap.mpr ⟨g,List.mem_range.mpr (by omega),?_⟩⟩⟩
  simp [h₃]

def exceptions (s j : ℕ) (p : List Row) : Bool :=
  decide (j=0) && p.all (fun r => decide (r.g=0)) &&
    XILONAI.LowCollision.special.contains
      (s-U p,s-V p,(p.filter (fun r => decide (r.u≠1 ∨ r.v≠1))).map (fun r => (r.u,r.v)))

def limit (s : ℕ) : ℤ := (s:ℤ)^2*(XILONAI.Energy.canonical s:ℤ)

def checkTree (s : ℕ) : ℕ → List Row → List Row → Bool
  | 0, p, _ =>
    if V p < U p then true else
      (List.range (s-max (U p) (V p)+1)).all fun j =>
        decide (limit s < scaledScore s j p) || exceptions s j p
  | n+1, p, pool =>
    if p.length≥3 && decide (limit s < prefixLowerFast s p (n+1)) then true else
      pool.all fun x =>
        if U p+x.u>s || V p+x.v>s then true else
          checkTree s n (p++[x]) (pool.filter (fun y => decide (rowLE x y)))

theorem checkTree_sound (s j r : ℕ) (p l pool : List Row)
    (h₆ : 6≤s) (h₁₇ : s≤17) (hr : l.length=r) (hrs : r≤s)
    (hP : l.Pairwise rowLE) (hpool : ∀ x∈l,x∈pool)
    (hu : U (p++l)≤s) (hv : V (p++l)≤s) (ho : U (p++l)≤V (p++l))
    (hj : j≤s-max (U (p++l)) (V (p++l)))
    (hc : checkTree s r p pool=true) :
    limit s < scaledScore s j (p++l) ∨ exceptions s j (p++l)=true := by
  induction r generalizing p l pool with
  | zero =>
    have h : l=[] := List.length_eq_zero_iff.mp hr
    subst l
    simp only [List.append_nil] at *
    rw [checkTree,if_neg (not_lt_of_ge ho)] at hc
    have H := List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))
    simpa only [Bool.or_eq_true,decide_eq_true_eq] using H
  | succ n ih =>
    rw [checkTree] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have hh := h.2
      refine .inl (prune_fast_sound s j p l h₆ h₁₇ (by omega) (by omega) hu hv hj _ ?_)
      rw [hr]
      exact hh
    · cases l with
      | nil => simp at hr
      | cons x l =>
        have hh := List.all_eq_true.mp hc x (hpool x (by simp))
        have hu₀ : U p+x.u≤s := by
          rw [U_app,show U (x::l)=x.u+U l by rfl] at hu
          omega
        have hv₀ : V p+x.v≤s := by
          rw [V_app,show V (x::l)=x.v+V l by rfl] at hv
          omega
        simp only [not_lt_of_ge hu₀,not_lt_of_ge hv₀,decide_false,Bool.false_or] at hh
        have hp := List.pairwise_cons.mp hP
        have H := ih (p++[x]) l (pool.filter (fun y => decide (rowLE x y)))
          (by simpa using hr) (by omega) hp.2 (fun y hy =>
            List.mem_filter.mpr ⟨hpool y (by simp [hy]),decide_eq_true (hp.1 _ hy)⟩)
          (by simpa only [List.append_assoc,List.singleton_append] using hu)
          (by simpa only [List.append_assoc,List.singleton_append] using hv)
          (by simpa only [List.append_assoc,List.singleton_append] using ho)
          (by simpa only [List.append_assoc,List.singleton_append] using hj) hh
        simpa only [List.append_assoc,List.singleton_append] using H

set_option maxHeartbeats 0
set_option maxRecDepth 100000

#print axioms checkTree_sound
end XILONAI.FiniteTypeC
