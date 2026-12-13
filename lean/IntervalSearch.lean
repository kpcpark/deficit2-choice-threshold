import TightExterior
namespace XILONAI.FiniteTypeC
set_option autoImplicit false
def minTab (s : ℕ) : Array (Array (Array ℤ)) :=
  Array.ofFn (n := s+1) fun k => tabulate s fun r a => minBalanced s r a k

def minLookup (s : ℕ) (T : Array (Array (Array ℤ))) (r a k : ℕ) : ℤ :=
  if k≤s then query s (fun n b => minBalanced s n b k) (T[k]?.getD #[]) r a
  else minBalanced s r a k

theorem minLookup_eq (s r a k : ℕ) : minLookup s (minTab s) r a k = minBalanced s r a k := by
  by_cases h : k≤s
  · have H : k<s+1 := by omega
    simp [minLookup,h,minTab,H,query_table]
  · simp [minLookup,h]

def intervalWith (s r k : ℕ) (T : Cache) (Tmin : Array (Array (Array ℤ))) (p : Moment) : ℤ :=
  let f := query s (floorF s) T.ext (p.a+r*k) p.b
  let L := neutralMin s r p.a p.b
  (s:ℤ)^(p.len+r+2) - (s:ℤ)*(p.pa*minLookup s Tmin r p.a k+
    p.pd*query s (fun n b => balanced s n b) T.marg r p.b) +
    (s:ℤ)*p.mixed*L + p.neutral*f*(if 0≤f then (L:ℤ) else (s:ℤ)^r)

theorem intervalWith_eq (s r k : ℕ) (p : List Row) :
    intervalWith s r k (cache s) (minTab s) (moment s p)=tightLower s p r k := by
  simp only [intervalWith,cache,moment,query_table,minLookup_eq,tightLower]

def intervalDFS (s : ℕ) (Q : ℤ) (T : Cache) (Tmin : Array (Array (Array ℤ))) (tab : Array (Array (List Row))) :
    ℕ → Moment → List Row → Bool
  | 0, m, p =>
    if m.b < m.a ∨ Q < leafBound s T m then true else
      (List.range (s-max m.a m.b+1)).all fun j =>
        decide (Q < scoreWith s j m) || exceptions s j p.reverse
  | n+1, m, p =>
    if (p.head?.map Row.u).getD 0 * (n+1) > s-m.a then true else
    if m.len≥3 && decide (Q < intervalWith s (n+1) ((p.head?.map Row.u).getD 0) T Tmin m) then true else
      (after p (budgetPool tab ((s-m.a)/(n+1)) (s-m.b))).all fun x =>
        intervalDFS s Q T Tmin tab n (step s m x) (x::p)

def checkInterval (s : ℕ) : Bool :=
  intervalDFS s (limit s) (cache s) (minTab s) (budgetTab s) s (moment s []) []

theorem intervalDFS_sound (s j r : ℕ) (p l : List Row) (h₆ : 6≤s) (h₁₇ : s≤17)
    (hr : l.length=r) (hrs : r≤s)
    (hP : l.Pairwise rowLE) (hfirst : ∀ x∈l, p.reverse.head?.all (fun y => decide (rowLE y x))=true)
    (hvalid : ∀ x∈l,x.Valid s)
    (hu : U (p++l)≤s) (hv : V (p++l)≤s) (ho : U (p++l)≤V (p++l))
    (hj : j≤s-max (U (p++l)) (V (p++l)))
    (hc : intervalDFS s (limit s) (cache s) (minTab s) (budgetTab s) r (moment s p) p.reverse=true) :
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
    rw [intervalDFS,intervalWith_eq] at hc
    have Hlower : ((p.reverse.head?.map Row.u).getD 0) * (n+1) ≤ s-U p := by
      have each (x : Row) (hx : x∈l) : (p.reverse.head?.map Row.u).getD 0≤x.u := by
        have h := hfirst x hx
        cases hh : p.reverse.head? with
        | none => simp [hh]
        | some y =>
          simp only [hh,Option.all,decide_eq_true_eq] at h
          simp only [hh,Option.map_some,Option.getD_some]
          unfold rowLE at h
          omega
      have H := sum_U_lower l ((p.reverse.head?.map Row.u).getD 0) each
      rw [hr] at H
      rw [U_app] at hu
      omega
    have Hlower' : ¬ (p.reverse.head?.map Row.u).getD 0 * (n+1) > s-(moment s p).a := not_lt_of_ge Hlower
    rw [if_neg Hlower'] at hc
    split at hc
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have Hforced (x : Row) (hx : x∈l) : (p.reverse.head?.map Row.u).getD 0 ≤ x.u := by
        have h := hfirst x hx
        cases hh : p.reverse.head? with
        | none => simp
        | some y =>
          simp only [hh,Option.all,decide_eq_true_eq] at h
          simp only [Option.map_some,Option.getD_some]
          unfold rowLE at h
          omega
      refine .inl (lt_of_lt_of_le ?_ (tightLower_sound s j _ p l (by omega) Hforced h₆ h₁₇ (by omega) hu hv hj))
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
        obtain ⟨hp,hq⟩ := List.pairwise_cons.mp hP
        have hroom : x.u≤(s-U p)/(n+1) := by
          apply (Nat.le_div_iff_mul_le (by omega)).2
          have lower (y : Row) (hy : y ∈ x::l) : x.u≤y.u := by
            rcases List.mem_cons.mp hy with rfl | hy
            · exact le_rfl
            · have H := hp y hy
              unfold rowLE at H
              omega
          have K := sum_U_lower (x::l) x.u lower
          rw [hr] at K
          rw [U_app] at hu
          omega
        have hbase : x ∈ budgetPool (budgetTab s) ((s-U p)/(n+1)) (s-V p) := by
          rw [budgetPool_eq s _ _ ((Nat.div_le_self _ _).trans (Nat.sub_le ..)) (by omega)]
          exact List.mem_filter.mpr ⟨mem_alphabet _ _ (hvalid _ (by simp)),decide_eq_true (by omega)⟩
        have hm := mem_after p.reverse x _ hbase (hfirst x (by simp))
        have hh := List.all_eq_true.mp hc x hm
        rw [moment_step,←List.reverse_concat] at hh
        have H := ih (p++[x]) l (by simpa using hr) (by omega) hq
          (by intro y hy; rw [List.reverse_concat]; exact decide_eq_true (hp y hy))
          (fun y hy => hvalid y (by simp [hy]))
          (by simpa only [List.append_assoc,List.singleton_append] using hu)
          (by simpa only [List.append_assoc,List.singleton_append] using hv)
          (by simpa only [List.append_assoc,List.singleton_append] using ho)
          (by simpa only [List.append_assoc,List.singleton_append] using hj) hh
        simpa only [List.append_assoc,List.singleton_append] using H

theorem interval_certificate (s j : ℕ) (l : List Row)
    (h₆ : 6≤s) (h₁₇ : s≤17)
    (hn : l.length=s) (hr : ∀ x∈l,x.Valid s)
    (hU : U l≤s) (hV : V l≤s) (hJ : j≤s-max (U l) (V l))
    (hcheck : checkInterval s=true) :
    limit s < scaledScore s j l ∨ exceptions s j (sortRows (orient l))=true := by
  have oriented (p : List Row) (hN : p.length=s) (hR : ∀ x∈p,x.Valid s)
      (hu : U p≤s) (hv : V p≤s) (hO : U p≤V p) (hj : j≤s-max (U p) (V p)) :
      limit s < scaledScore s j p ∨ exceptions s j (sortRows p)=true := by
    have H := sort_perm p
    have hlen : (sortRows p).length=s := H.length_eq.trans hN
    have hvalid : ∀ x∈sortRows p,x.Valid s := fun x hx => hR x (H.mem_iff.mp hx)
    have Q := intervalDFS_sound s j s [] (sortRows p) h₆ h₁₇ hlen le_rfl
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

#print axioms interval_certificate
end XILONAI.FiniteTypeC
