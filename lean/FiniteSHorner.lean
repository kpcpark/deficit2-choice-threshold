import FiniteSFast
namespace XILONAI.FiniteS
set_option autoImplicit false

inductive Horner where
  | val : ℕ → Horner
  | node : ℕ → Horner → Horner → Horner

def Horner.eval (z : Array ℕ) : Horner → ℕ
  | .val c => c
  | .node k off on =>
    let a := z[k]?.getD 0
    if a=0 then off.eval z else off.eval z+a*on.eval z

def offTerms (k : ℕ) (ts : List (ℕ×List ℕ)) := ts.filter fun t => k∉t.2
def onTerms (k : ℕ) (ts : List (ℕ×List ℕ)) :=
  (ts.filter fun t => k∈t.2).map fun (b,t) => (b,t.erase k)

def horner : List ℕ → List (ℕ×List ℕ) → Horner
  | [], ts => .val (ts.map Prod.fst).sum
  | k::ks,ts =>
    let ys := onTerms k ts
    if ys.isEmpty then horner ks (offTerms k ts)
    else .node k (horner ks (offTerms k ts)) (horner ks ys)

def wSum (z : Array ℕ) (ts : List (ℕ×List ℕ)) := (ts.map fun (b,t) => b*termProd z t).sum

theorem wSum_split (z : Array ℕ) (k : ℕ) (ts : List (ℕ×List ℕ)) :
    wSum z ts = wSum z (offTerms k ts) + (z[k]?.getD 0)*wSum z (onTerms k ts) := by
  induction ts with
  | nil => simp [wSum,offTerms,onTerms]
  | cons p ps ih =>
    obtain ⟨b,t⟩ := p
    have H : wSum z ((b,t)::ps)=b*termProd z t+wSum z ps := rfl
    by_cases h : k∈t
    · have E : z[k]?.getD 0 * termProd z (t.erase k) = termProd z t := by
        simp only [termProd_eq]
        exact List.prod_map_erase (fun i : ℕ => z[i]?.getD 0) h
      have O : offTerms k ((b,t)::ps)=offTerms k ps := by simp [offTerms,h]
      have N : onTerms k ((b,t)::ps)=(b,t.erase k)::onTerms k ps := by simp [onTerms,h]
      rw [H,←E,ih,O,N]
      change _ = wSum z (offTerms k ps) + z[k]?.getD 0 *
        (b*termProd z (t.erase k)+wSum z (onTerms k ps))
      ring
    · have O : offTerms k ((b,t)::ps)=(b,t)::offTerms k ps := by simp [offTerms,h]
      have N : onTerms k ((b,t)::ps)=onTerms k ps := by simp [onTerms,h]
      rw [H,ih,O,N]
      change _ = (b*termProd z t+wSum z (offTerms k ps)) +
        z[k]?.getD 0*wSum z (onTerms k ps)
      omega

theorem horner_eq (z : Array ℕ) (ks : List ℕ) (ts : List (ℕ×List ℕ))
    (h : ∀ t∈ts, t.2.Nodup ∧ ∀ k∈t.2,k∈ks) :
    (horner ks ts).eval z=wSum z ts := by
  induction ks generalizing ts with
  | nil =>
    simp only [horner,Horner.eval,wSum]
    congr 1
    apply List.map_congr_left
    rintro ⟨b,t⟩ ht
    have E : t=[] := List.eq_nil_iff_forall_not_mem.mpr fun k hk => List.not_mem_nil ((h _ ht).2 k hk)
    simp [E,termProd]
  | cons k ks ih =>
    have off (t : ℕ×List ℕ) (ht : t∈offTerms k ts) :
        t.2.Nodup ∧ ∀ j∈t.2,j∈ks := by
      have ⟨a,b⟩ := List.mem_filter.mp ht
      refine ⟨(h _ a).1,?_⟩
      intro j hj
      have hn : k∉t.2 := of_decide_eq_true b
      exact (List.mem_cons.mp ((h _ a).2 j hj)).resolve_left (fun e => hn (e ▸ hj))
    have on (t : ℕ×List ℕ) (ht : t∈onTerms k ts) :
        t.2.Nodup ∧ ∀ j∈t.2,j∈ks := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      have ⟨a,_⟩ := List.mem_filter.mp hu
      refine ⟨(h _ a).1.erase _,?_⟩
      intro j hj
      have hN : k∉u.2.erase k := (h _ a).1.not_mem_erase
      exact (List.mem_cons.mp ((h _ a).2 j (List.mem_of_mem_erase hj))).resolve_left (fun e => hN (e ▸ hj))
    rw [horner]
    by_cases he : (onTerms k ts).isEmpty
    · rw [if_pos he,ih _ off,wSum_split z k ts,List.isEmpty_iff.mp he]
      simp [wSum]
    · rw [if_neg he,Horner.eval,ih _ off,wSum_split z k ts]
      split
      · simp [*]
      · rw [ih _ on]

def hornerOrder := nonsingles ++ singles

theorem term_keys : ∀ t∈terms,t.Nodup ∧ ∀ k∈t,k∈hornerOrder := by native_decide

def hornerCheck (s : ℕ) : Bool :=
  let poly := horner hornerOrder (weightedTerms s)
  let bound := XILONAI.Energy.canonical s
  scan (fun z => bound < poly.eval z)
    nonsingles (Array.replicate 5 s) (Array.replicate 32 0) 0

theorem hornerCheck_eq (s : ℕ) : hornerCheck s = thresholdCheck s := by
  have H (z : Array ℕ) : (horner hornerOrder (weightedTerms s)).eval z =
      XILONAI.FiniteT.evalTerms s s z terms := by
    rw [horner_eq z _ _ (by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact term_keys u hu)]
    rw [←fastEval_eq,fastEval,fold_add,zero_add]
    rfl
  simp only [hornerCheck,thresholdCheck,H]

#print axioms hornerCheck_eq
end XILONAI.FiniteS
