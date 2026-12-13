import FiniteSScan
namespace XILONAI.FiniteS
set_option autoImplicit false

def termProd (z : Array ℕ) : List ℕ → ℕ
  | [] => 1
  | i::is =>
    let v := z[i]?.getD 0
    if v = 0 then 0 else v * termProd z is

theorem termProd_eq (z : Array ℕ) (l : List ℕ) :
    termProd z l = (l.map (fun k => z[k]?.getD 0)).prod := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [termProd,List.map_cons,List.prod_cons,ih]
    split <;> simp_all

def weightedTerms (s : ℕ) : List (ℕ × List ℕ) := terms.map fun t => (s^(s-t.length),t)

def fastEval (ts : List (ℕ × List ℕ)) (z : Array ℕ) : ℕ :=
  ts.foldl (fun u (b,t) => u+b*termProd z t) 0

theorem fold_add (ts : List (ℕ × List ℕ)) (z : Array ℕ) (a : ℕ) :
    ts.foldl (fun u (b,t) => u+b*termProd z t) a =
      a + (ts.map fun (b,t) => b*termProd z t).sum := by
  induction ts generalizing a with
  | nil => simp
  | cons t ts ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem fastEval_eq (s : ℕ) (z : Array ℕ) :
    fastEval (weightedTerms s) z = XILONAI.FiniteT.evalTerms s s z terms := by
  rw [fastEval,fold_add]
  simp only [zero_add,weightedTerms,XILONAI.FiniteT.evalTerms,List.map_map,
    Function.comp_def,termProd_eq,mul_comm]

def fastCheck (s : ℕ) : Bool :=
  let ts := weightedTerms s
  scan (fun z => XILONAI.Energy.canonical s < fastEval ts z)
    nonsingles (Array.replicate 5 s) (Array.replicate 32 0) 0

theorem fastCheck_eq (s : ℕ) : fastCheck s = thresholdCheck s := by
  simp only [fastCheck,thresholdCheck,fastEval_eq]

#print axioms fastCheck_eq
end XILONAI.FiniteS
