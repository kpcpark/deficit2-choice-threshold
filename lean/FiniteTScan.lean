import LeafProduct
import LeeTriangleDomain
namespace XILONAI.FiniteT
open Finset
set_option autoImplicit false

def triangleMasks : List ℕ := [1,2,3,4,5,6]
def mask (Q : Finset (Fin 4)) : ℕ := ∑ i∈Q, 2^i.val

def triangleCoeffs (s a b c : ℕ) : Array ℕ :=
  #[0,s-a-b,s-a-c,a,s-b-c,b,c]

def choices (s : ℕ) (x : Array ℕ) : List ℕ → ℕ → Array ℕ → List (ℕ×Array ℕ)
  | [], used, z =>
      (List.range (s-used+1)).map fun j => (s-used-j,z.set! 8 j)
  | k::ks, used, z =>
      (List.range (min (x[k]?.getD 0) (s-used)+1)).flatMap fun j =>
        let y := (z.set! k ((x[k]?.getD 0)-j)).set! (k+8) j
        choices s x ks (used+j) y

def allCoverTerms : List (List ℕ) := [[1, 14], [2, 13], [3, 12], [3, 13], [3, 14], [4, 11], [5, 10], [5, 11], [5, 14], [6, 9], [6, 11], [6, 13], [9, 14], [10, 13], [11, 12], [11, 13], [11, 14], [13, 14], [1, 2, 12], [1, 4, 10], [1, 6, 8], [1, 6, 10], [1, 6, 12], [1, 10, 12], [2, 4, 9], [2, 5, 8], [2, 5, 9], [2, 5, 12], [2, 9, 12], [3, 4, 8], [3, 4, 9], [3, 4, 10], [3, 5, 8], [3, 5, 9], [3, 6, 8], [3, 6, 10], [4, 9, 10], [5, 6, 8], [5, 6, 12], [9, 10, 12], [1, 2, 4, 8]]
def triCoverTerms : List (List ℕ) := [[1, 6], [2, 5], [3, 4], [3, 5], [3, 6], [5, 6], [1, 2, 4]]

def unmask (m : ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun i => m.testBit i.val

def listCoverSets (terms : List (List ℕ)) : Finset (Finset (Finset (Fin 4))) :=
  (terms.map fun cs => (cs.map unmask).toFinset).toFinset

def evalTerms (s degree : ℕ) (x : Array ℕ) (terms : List (List ℕ)) : ℕ :=
  (terms.map fun t => (t.map fun k => x[k]?.getD 0).prod * s^(degree-t.length)).sum

def checkT (s : ℕ) : Bool :=
  let m := s-2
  let V := allCoverTerms
  let W := triCoverTerms
  let maxima := Array.ofFn (n := s+1) fun d => maxProduct s m d.val
  let cutoff : ℤ := XILONAI.FiniteTypeC.limit s
  (List.range s).all fun ai =>
    (List.range s).all fun bi =>
      (List.range s).all fun ci =>
        let (a,b,c) := (ai+1,bi+1,ci+1)
        if a+b>s || a+c>s || b+c>s then true else
          let x := triangleCoeffs s a b c
          let w := evalTerms s 3 x W
          (choices s x triangleMasks 0 (Array.replicate 16 0)).all fun (d,z) =>
            let v := evalTerms s 4 z V
            let k : ℤ := (v:ℤ)-(s:ℤ)*w
            let P := if k<0 then maxima[d]?.getD 0 else (s-d)*s^(m-1)
            decide (cutoff < (s:ℤ)^(s-1)*w+k*P)

end XILONAI.FiniteT
