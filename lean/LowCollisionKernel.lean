import Lean

namespace XILONAI
namespace LowCollision

abbrev Poly := List Int
abbrev Row := Nat × Nat
abbrev Case := Nat × Nat × List Row

def add : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: add as bs

def scale (a : Int) (p : Poly) : Poly := p.map (a * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: as, b => add (scale a b) (0 :: mul as b)

def prod (ps : List Poly) : Poly := ps.foldl mul [1]

def pow (p : Poly) (k : Nat) : Poly := prod (List.replicate k p)

def lin (q : Nat := 0) : Poly := [18 - (q : Int), 1]

def c2 (n : Nat) : Nat := n * (n - 1) / 2

def centres : List (Nat × Nat × List Nat) :=
  (List.range 4).flatMap fun d => (List.range 4).flatMap fun a =>
  (List.range 2).flatMap fun b =>
    let h := c2 d + a + 3*b
    if h > 3 then [] else
      [(d, h, List.replicate (d+a+2*b) 0 ++ List.replicate a 2 ++ List.replicate b 3)]

def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x :: xs => (x,xs) :: (picks xs).map (fun (v, r) => (v,x::r))

def couplings : List Nat → List Nat → List (List Row)
  | [], bs => [bs.map (fun v => (1,v))]
  | u :: us, bs =>
      (couplings us bs).map ((u,1) :: ·) ++
      (picks bs).flatMap (fun (v,r) => (couplings us r).map ((u,v) :: ·))

def insertRow (r : Row) : List Row → List Row
  | [] => [r]
  | x :: xs =>
    if decide (r.1 < x.1 ∨ (r.1 = x.1 ∧ r.2 ≤ x.2))
    then r :: x :: xs else x :: insertRow r xs

def sorted : List Row → List Row
  | [] => []
  | r :: rs => insertRow r (sorted rs)

def uniq : List Case → List Case
  | [] => []
  | z :: zs =>
    let tail := uniq zs
    if tail.contains z then tail else z :: tail

def allCases : List Case :=
  uniq (centres.flatMap fun (d,a,A) => centres.flatMap fun (e,b,B) =>
    if d < e || a+b > 3 then [] else
      (couplings A B).map (fun r => (d,e,sorted r)))

def special : List Case := [
  (0,0,[]), (1,1,[(0,0)]), (1,0,[(0,1)]), (1,1,[(0,1),(1,0)]),
  (0,0,[(0,1),(2,1)]), (0,0,[(1,0),(1,2)])]

def termsE (pre : List Row) : List Row → List Poly
  | [] => []
  | (u,v) :: tail =>
    scale (u*v : Nat)
        (prod ((pre ++ tail).map (fun (w,z) => lin (w+z)))) ::
    termsE ((u,v) :: pre) tail

def cleared (d e : Nat) (rs : List Row) : Poly :=
  let k := rs.length
  let L := prod (rs.map (fun (u,_) => lin u))
  let M := prod (rs.map (fun (_,v) => lin v))
  let N := prod (rs.map (fun (u,v) => lin (u+v)))
  let E := (termsE [] rs).foldl add [0]
  let a := add (scale 2 (mul (lin 0) (pow (lin 1) k)))
    (scale (-1) (add (mul (lin d) L) (mul (lin e) M)))
  let b1 := prod [lin d,lin e,N,pow (lin 2) 2]
  let b2 := prod [lin 0,lin k,N,lin 2]
  let b3 := prod [lin 0,pow (lin 2) 2,E]
  let b4 := prod [pow (lin 0) 2,add (pow (lin 2) 2) (lin 0),pow (lin 2) k]
  add (scale 8 (prod [lin 0,pow (lin 2) (k+2),a]))
      (scale 3 (mul (pow (lin 1) k) (add (add b1 b2) (add b3 (scale (-1) b4)))))

def passes (z : Case) : Bool :=
  if special.contains z then true else
    match cleared z.1 z.2.1 z.2.2 with
    | [] => false
    | a :: tail => decide (a > 0) && tail.all (fun v => decide (0 ≤ v))

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_count : allCases.length = 225 := by decide +kernel
theorem all_exceptions_present : special.all (fun z => allCases.contains z) = true := by decide +kernel
theorem low_collision_polynomials : allCases.all passes = true := by decide +kernel

#print axioms profile_count
#print axioms all_exceptions_present
#print axioms low_collision_polynomials

end LowCollision
end XILONAI
