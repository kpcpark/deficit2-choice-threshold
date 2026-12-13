import PairBounds
namespace XILONAI.FiniteTypeC
set_option autoImplicit false

def pairAlphabet (s : ℕ) : List Row :=
  (List.range (s+1)).flatMap fun u =>
    (List.range (s+1)).map fun v => ⟨u,v,u+v-s⟩

theorem mem_pairAlphabet (s : ℕ) (x : Row) (h : x.Valid s ∧ x.g=x.u+x.v-s) :
    x ∈ pairAlphabet s := by
  obtain ⟨u,v,g⟩ := x
  obtain ⟨⟨a,b,c⟩,e⟩ := h
  simp only [Row.u,Row.v,Row.g] at *
  subst g
  apply List.mem_flatMap.mpr
  exact ⟨u,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨v,List.mem_range.mpr (by omega),rfl⟩⟩

def pairTab (s : ℕ) : Array (Array (List Row)) :=
  let p := pairAlphabet s
  Array.ofFn (n := s+1) fun a => Array.ofFn (n := s+1) fun b => eligible p a b

theorem pairTab_eq (s a b : ℕ) (ha : a≤s) (hb : b≤s) :
    budgetPool (pairTab s) a b = eligible (pairAlphabet s) a b := by
  have ra : a<s+1 := by omega
  have rb : b<s+1 := by omega
  simp [budgetPool,pairTab,ra,rb]

def pairDFS (s : ℕ) (allowed : List (List (ℕ×ℕ))) (Q : ℤ) (T : Cache) (tab : Array (Array (List Row))) :
    ℕ → Moment → List Row → Bool
  | 0, m, p =>
    if m.b < m.a ∨ m.a+m.b<s ∨ Q < pairScore s m then true
    else allowed.contains (p.reverse.map pairOf)
  | n+1, m, p =>
    if (p.head?.map Row.u).getD 0 * (n+1) > s-m.a then true else
    if m.len≥3 && decide (Q < pairLower s (n+1) ((p.head?.map Row.u).getD 0) T m) then true else
      (after p (budgetPool tab ((s-m.a)/(n+1)) (s-m.b))).all fun x =>
        pairDFS s allowed Q T tab n (step s m x) (x::p)

def checkPairs (s : ℕ) (allowed : List (List (ℕ×ℕ))) : Bool :=
  pairDFS s allowed (pairThreshold s) (cache s) (pairTab s) s (moment s []) []

theorem pairDFS_sound (s r : ℕ) (allowed : List (List (ℕ×ℕ))) (p l : List Row) (h₆ : 6≤s) (h₁₇ : s≤17)
    (hr : l.length=r) (hrs : r≤s)
    (hP : l.Pairwise rowLE) (hfirst : ∀ x∈l, p.reverse.head?.all (fun y => decide (rowLE y x))=true)
    (hvalid : ∀ x∈l,x.Valid s ∧ x.g=x.u+x.v-s)
    (hu : U (p++l)≤s) (hv : V (p++l)≤s) (ho : U (p++l)≤V (p++l))
    (hmass : s≤U (p++l)+V (p++l))
    (hc : pairDFS s allowed (pairThreshold s) (cache s) (pairTab s) r (moment s p) p.reverse=true) :
    pairThreshold s < pairScore s (moment s (p++l)) ∨ (p++l).map pairOf ∈ allowed := by
  induction r generalizing p l with
  | zero =>
    have h : l=[] := List.length_eq_zero_iff.mp hr
    subst l
    simp only [List.append_nil] at *
    by_cases H : pairThreshold s < pairScore s (moment s p)
    · exact .inl H
    · right
      rw [pairDFS] at hc
      simp only [show (moment s p).a=U p from rfl,show (moment s p).b=V p from rfl,
        not_lt_of_ge ho,not_lt_of_ge hmass,H,false_or,if_false,List.reverse_reverse] at hc
      exact List.contains_iff_mem.mp hc
  | succ n ih =>
    rw [pairDFS] at hc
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
      have Hforced (x : Row) (hx : x∈l) : (p.reverse.head?.map Row.u).getD 0≤x.u := by
        have h := hfirst x hx
        cases hh : p.reverse.head? with
        | none => simp
        | some y =>
          simp only [hh,Option.all,decide_eq_true_eq] at h
          simp only [Option.map_some,Option.getD_some]
          unfold rowLE at h
          omega
      refine .inl (lt_of_lt_of_le ?_ (pairLower_sound s _ p l h₆ h₁₇ (by omega) (by omega) Hforced hu hv))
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
        have hbase : x ∈ budgetPool (pairTab s) ((s-U p)/(n+1)) (s-V p) := by
          rw [pairTab_eq s _ _ ((Nat.div_le_self _ _).trans (Nat.sub_le ..)) (by omega)]
          exact List.mem_filter.mpr ⟨mem_pairAlphabet _ _ (hvalid _ (by simp)),decide_eq_true (by omega)⟩
        have hm := mem_after p.reverse x _ hbase (hfirst x (by simp))
        have hh := List.all_eq_true.mp hc x hm
        rw [moment_step,←List.reverse_concat] at hh
        have H := ih (p++[x]) l (by simpa using hr) (by omega) hq
          (by intro y hy; rw [List.reverse_concat]; exact decide_eq_true (hp y hy))
          (fun y hy => hvalid y (by simp [hy]))
          (by simpa only [List.append_assoc,List.singleton_append] using hu)
          (by simpa only [List.append_assoc,List.singleton_append] using hv)
          (by simpa only [List.append_assoc,List.singleton_append] using ho)
          (by simpa only [List.append_assoc,List.singleton_append] using hmass) hh
        simpa only [List.append_assoc,List.singleton_append] using H


theorem pair_certificate (s : ℕ) (allowed : List (List (ℕ×ℕ))) (l : List Row)
    (h₆ : 6≤s) (h₁₇ : s≤17) (hn : l.length=s)
    (hr : ∀ x∈l,x.Valid s ∧ x.g=x.u+x.v-s) (hp : l.Pairwise rowLE)
    (hU : U l≤s) (hV : V l≤s) (ho : U l≤V l) (hm : s≤U l+V l)
    (hcheck : checkPairs s allowed=true) :
    pairThreshold s < pairScore s (moment s l) ∨ l.map pairOf ∈ allowed := by
  simpa only [List.nil_append] using
    pairDFS_sound s s allowed [] l h₆ h₁₇ hn le_rfl hp (by simp [Option.all]) hr
      (by simpa) (by simpa) (by simpa) (by simpa) hcheck

#print axioms pair_certificate
end XILONAI.FiniteTypeC
