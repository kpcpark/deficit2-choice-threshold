import ScanUnordered

namespace XILONAI.FiniteTypeC
set_option autoImplicit false

def tabulate (n : ℕ) (f : ℕ → ℕ → ℤ) : Array (Array ℤ) :=
  Array.ofFn (n := n+1) fun i => Array.ofFn (n := n+1) fun j => f i j

def query (n : ℕ) (f : ℕ → ℕ → ℤ) (t : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  if i≤n ∧ j≤n then (t[i]?.getD #[])[j]?.getD 0 else f i j

theorem query_table (n : ℕ) (f : ℕ → ℕ → ℤ) (i j : ℕ) :
    query n f (tabulate n f) i j = f i j := by
  by_cases h : i≤n ∧ j≤n
  · have hi : i<n+1 := by omega
    have hj : j<n+1 := by omega
    simp [query,h,tabulate,Array.getElem?_eq_getElem,hi,hj]
  · simp [query,h]

structure Moment where
  len : ℕ
  a : ℕ
  b : ℕ
  pa : ℕ
  pd : ℕ
  neutral : ℕ
  mixed : ℕ

def moment (s : ℕ) (p : List Row) : Moment :=
  ⟨p.length,U p,V p,PA s p,PD s p,N s p,E s p⟩

def step (s : ℕ) (p : Moment) (x : Row) : Moment :=
  let nr := x.rho s
  ⟨p.len+1,p.a+x.u,p.b+x.v,p.pa*(s-x.u),p.pd*(s-x.v),
    p.neutral*nr,p.mixed*nr+p.neutral*x.pair⟩

theorem moment_step (s : ℕ) (p : List Row) (x : Row) :
    step s (moment s p) x = moment s (p++[x]) := by
  simp only [step,moment,List.length_append,List.length_cons,List.length_nil,U_app,V_app,PA_app,PD_app,N_app,E_app]
  congr 1 <;> simp [U,V,PA,PD,product,E]

structure Cache where
  marg : Array (Array ℤ)
  ext : Array (Array ℤ)

def cache (s : ℕ) : Cache := ⟨tabulate s (fun r a => balanced s r a), tabulate s (floorF s)⟩

def lowerWith (s r : ℕ) (T : Cache) (p : Moment) : ℤ :=
  let f := query s (floorF s) T.ext p.a p.b
  let L := neutralMin s r p.a p.b
  (s:ℤ)^(p.len+r+2) - (s:ℤ)*(p.pa*query s (fun n a => balanced s n a) T.marg r p.a+
    p.pd*query s (fun n b => balanced s n b) T.marg r p.b) +
    (s:ℤ)*p.mixed*L + p.neutral*f*(if 0≤f then (L:ℤ) else (s:ℤ)^r)

theorem lowerWith_eq (s r : ℕ) (p : List Row) :
    lowerWith s r (cache s) (moment s p)=prefixLowerFast s p r := by
  simp only [lowerWith,cache,moment,query_table,prefixLowerFast]

def scoreWith (s j : ℕ) (p : Moment) : ℤ :=
  (s:ℤ)^(p.len+2)-(s:ℤ)*p.a*p.pa-(s:ℤ)*p.b*p.pd+
    exterior s p.a p.b j*p.neutral+(s:ℤ)*p.mixed

def checkWith (s : ℕ) (T : Cache) : ℕ → Moment → List Row → List Row → Bool
  | 0, m, p, _ =>
    if m.b < m.a then true else
      (List.range (s-max m.a m.b+1)).all fun j =>
        decide (limit s < scoreWith s j m) || exceptions s j p.reverse
  | n+1, m, p, pool =>
    if m.len≥3 && decide (limit s < lowerWith s (n+1) T m) then true else
      pool.all fun x =>
        if m.a+x.u>s || m.b+x.v>s then true else
          checkWith s T n (step s m x) (x::p) (pool.filter (fun y => decide (rowLE x y)))

theorem checkWith_eq (s r : ℕ) (p pool : List Row) :
    checkWith s (cache s) r (moment s p) p.reverse pool=checkTree s r p pool := by
  induction r generalizing p pool with
  | zero => simp [checkWith,checkTree,moment,scoreWith,scaledScore] <;> rfl
  | succ n ih =>
    rw [checkWith,checkTree,lowerWith_eq]
    simp only [show (moment s p).len=p.length from rfl]
    by_cases H : (decide (p.length≥3) && decide (limit s<prefixLowerFast s p (n+1)))=true
    · simp only [if_pos H]
    · simp only [if_neg H, show (moment s p).a=U p from rfl, show (moment s p).b=V p from rfl]
      apply congrArg (List.all pool)
      funext x
      by_cases h : (decide (s<U p+x.u) || decide (s<V p+x.v))=true
      · simp only [if_pos h]
      · simp only [if_neg h]
        rw [moment_step,←List.reverse_concat,ih]

def checkCached (s : ℕ) : Bool :=
  checkWith s (cache s) s (moment s []) [] (alphabet s)

theorem checkCached_eq (s : ℕ) : checkCached s = checkTree s s [] (alphabet s) :=
  checkWith_eq s s [] (alphabet s)

#print axioms checkCached_eq
end XILONAI.FiniteTypeC
