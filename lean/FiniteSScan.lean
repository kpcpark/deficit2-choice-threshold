import FiniteTNormalize
namespace XILONAI.FiniteS
set_option autoImplicit false

def decode5 (m : ℕ) : Finset (Fin 5) := Finset.univ.filter fun i => m.testBit i.val
def allowed : List ℕ := (List.range 32).filter fun m => 0<m && (decode5 m).card≤3
def singles : List ℕ := [1,2,4,8,16]
def nonsingles : List ℕ := (allowed.filter fun m => (decode5 m).card=3) ++
  (allowed.filter fun m => (decode5 m).card=2)

def pickUpTo (d : ℕ) (l : List ℕ) : List (List ℕ) :=
  match d,l with
  | 0,_ => [[]]
  | _+1,[] => [[]]
  | d+1,k::ks => pickUpTo (d+1) ks ++ (pickUpTo d ks).map (k::·)

def joined (l : List ℕ) : ℕ := l.foldl (· ||| ·) 0

def isTerm (l : List ℕ) : Bool :=
  l.length≥3 && joined l == 31 && l.all fun k => joined (l.erase k) != 31

def terms : List (List ℕ) := (pickUpTo 5 allowed).filter isTerm

def capacity (k : ℕ) (left : Array ℕ) : ℕ :=
  (List.range 5).foldl (fun n i => if k.testBit i then min n (left[i]?.getD 0) else n)
    (left[0]?.getD 0 + left[1]?.getD 0 + left[2]?.getD 0 + left[3]?.getD 0 + left[4]?.getD 0)

def consume (k n : ℕ) (left : Array ℕ) : Array ℕ :=
  (List.range 5).foldl (fun arr i =>
    if k.testBit i then arr.set! i ((left[i]?.getD 0)-n) else arr) left

def finish (left z : Array ℕ) : Array ℕ :=
  (List.range 5).foldl (fun arr i => arr.set! (2^i) (left[i]?.getD 0)) z

def scan (q : Array ℕ → Bool) : List ℕ → Array ℕ → Array ℕ → ℕ → Bool
  | [], left, z, _ => q (finish left z)
  | k::ks,left,z,banned =>
    if banned.testBit k then scan q ks left z banned
    else
      scan q ks left z banned &&
        let b := ks.foldl (fun b m => if k|||m=31 then b ||| 2^m else b) banned
        (List.range (capacity k left)).all fun j =>
          scan q ks (consume k (j+1) left) (z.set! k (j+1)) b

def thresholdCheck (s : ℕ) : Bool :=
  let ts := terms
  scan (fun z => XILONAI.Energy.canonical s < XILONAI.FiniteT.evalTerms s s z ts)
    nonsingles (Array.replicate 5 s) (Array.replicate 32 0) 0

end XILONAI.FiniteS
