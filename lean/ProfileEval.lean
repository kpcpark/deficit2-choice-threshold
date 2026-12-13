import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import LowCollisionKernel

namespace XILONAI.LowCollision

def eval (t : ℝ) : Poly → ℝ
  | [] => 0
  | a :: as => (a : ℝ) + t * eval t as

@[simp] theorem eval_nil (t : ℝ) : eval t [] = 0 := rfl
@[simp] theorem eval_cons (t : ℝ) (a : ℤ) (as : Poly) :
    eval t (a :: as) = (a : ℝ) + t * eval t as := rfl

@[simp] theorem eval_add (t : ℝ) (a b : Poly) :
    eval t (add a b) = eval t a + eval t b := by
  induction a generalizing b with
  | nil => simp [add]
  | cons a as ih =>
    cases b with
    | nil => simp [add]
    | cons b bs => simp [add, ih]; ring

@[simp] theorem eval_scale (t : ℝ) (a : ℤ) (b : Poly) :
    eval t (scale a b) = a * eval t b := by
  induction b with
  | nil => simp [scale]
  | cons b bs ih =>
    simp [scale, show eval t (List.map (fun x => a*x) bs) =
      (a:ℝ) * eval t bs from ih]
    ring

@[simp] theorem eval_mul (t : ℝ) (a b : Poly) :
    eval t (mul a b) = eval t a * eval t b := by
  induction a with
  | nil => simp [mul]
  | cons a as ih => simp [mul, ih]; ring

theorem eval_foldl_mul (t : ℝ) (ps : List Poly) (p : Poly) :
    eval t (ps.foldl mul p) = eval t p * (ps.map (eval t)).prod := by
  induction ps generalizing p with
  | nil => simp
  | cons a as ih => simp [ih, mul_assoc]

theorem eval_foldl_add (t : ℝ) (ps : List Poly) (p : Poly) :
    eval t (ps.foldl add p) = eval t p + (ps.map (eval t)).sum := by
  induction ps generalizing p with
  | nil => simp
  | cons a as ih => simp [ih, add_assoc]

@[simp] theorem eval_prod (t : ℝ) (ps : List Poly) :
    eval t (prod ps) = (ps.map (eval t)).prod := by
  simp [prod, eval_foldl_mul]

@[simp] theorem eval_pow (t : ℝ) (p : Poly) (k : ℕ) :
    eval t (pow p k) = eval t p ^ k := by simp [pow]

@[simp] theorem eval_lin (s : ℝ) (q : ℕ) :
    eval (s - 18) (lin q) = s - q := by
  simp [lin]

def erasedSum (s : ℝ) (pre : List Row) : List Row → ℝ
  | [] => 0
  | (u,v)::tail =>
    (u:ℝ) * (v:ℝ) *
      (((pre ++ tail).map fun (w,z) => s - ((w+z:ℕ):ℝ)).prod)
    + erasedSum s ((u,v)::pre) tail

theorem eval_terms (s : ℝ) (p r : List Row) :
    ((termsE p r).map (eval (s - 18))).sum = erasedSum s p r := by
  induction r generalizing p with
  | nil => rfl
  | cons row r ih =>
    obtain ⟨u,v⟩ := row
    simp [termsE, erasedSum, ih, Function.comp_def]

def lintProd (s : ℝ) (r : List Row) (f : Row → ℕ) : ℝ :=
  (r.map (fun row => s - f row)).prod

theorem eval_lintProd (s : ℝ) (r : List Row) (f : Row → ℕ) :
    eval (s-18) (prod (r.map (fun row => lin (f row)))) = lintProd s r f := by
  simp [lintProd, Function.comp_def]

/-- Evaluation at s-18 is the denominator-cleared expression in s. -/
theorem eval_cleared (s : ℝ) (d e : ℕ) (r : List Row) :
    let k := r.length
    let l := lintProd s r Prod.fst
    let m := lintProd s r Prod.snd
    let n := lintProd s r (fun row => row.1 + row.2)
    let E := erasedSum s [] r
    eval (s-18) (cleared d e r) =
    8*s*(s-2)^(k+2)*(2*s*(s-1)^k-((s-d)*l+(s-e)*m)) +
    3*(s-1)^k*((s-d)*(s-e)*n*(s-2)^2 +
      s*(s-k)*n*(s-2) + s*(s-2)^2*E -
      s^2*((s-2)^2+s)*(s-2)^k) := by
  simp [cleared, eval_foldl_add, eval_terms, Function.comp_def, lintProd]
  ring

theorem eval_nonneg (t : ℝ) (ht : 0 ≤ t) (p : Poly)
    (hp : ∀ a ∈ p, 0 ≤ a) : 0 ≤ eval t p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha : (0:ℝ) ≤ a := by exact_mod_cast hp a (by simp)
    exact add_nonneg ha (mul_nonneg ht (ih (fun b hb => hp b (by simp [hb]))))

theorem eval_pos_of_passes (s : ℝ) (hs : 18 ≤ s) (z : Case)
    (hz : z ∉ special) (hp : passes z = true) :
    0 < eval (s-18) (cleared z.1 z.2.1 z.2.2) := by
  have hh : special.contains z = false := by simpa using hz
  simp only [passes, hh, Bool.false_eq_true, if_false] at hp
  cases h : cleared z.1 z.2.1 z.2.2 with
  | nil => simp [h] at hp
  | cons a p =>
    rw [h] at hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
    have ha : (0:ℝ)<a := by exact_mod_cast hp.1
    rw [eval_cons]
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr hs)
      (eval_nonneg (s-18) (sub_nonneg.mpr hs) p (fun b hb => hp.2 b hb)))

noncomputable def aScaled (s : ℝ) (d e : ℕ) (r : List Row) : ℝ :=
  2 - ((s-d)*lintProd s r Prod.fst + (s-e)*lintProd s r Prod.snd) /
    (s * (s-1)^r.length)

noncomputable def bScaled (s : ℝ) (d e : ℕ) (r : List Row) : ℝ :=
  let k := r.length
  let n := lintProd s r (fun row => row.1 + row.2)
  let E := erasedSum s [] r
  ((s-d)*(s-e)*n*(s-2)^2 + s*(s-k)*n*(s-2) +
      s*(s-2)^2*E - s^2*((s-2)^2+s)*(s-2)^k) / (s^2*(s-2)^(k+2))

theorem eval_scaled (s : ℝ) (hs : 2 < s) (d e : ℕ) (r : List Row) :
    eval (s-18) (cleared d e r) =
      (s^2*(s-1)^r.length*(s-2)^(r.length+2)) *
        (8*aScaled s d e r+3*bScaled s d e r) := by
  have h0 : s ≠ 0 := by positivity
  have h1 : s-1 ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans (by norm_num) hs))
  have h2 : s-2 ≠ 0 := ne_of_gt (sub_pos.mpr hs)
  rw [eval_cleared]
  unfold aScaled bScaled
  dsimp only
  field_simp [h0,h1,h2]

theorem certificate_gap (s F G : ℝ) (hs : 18 ≤ s) (z : Case)
    (hz : z ∉ special) (hp : passes z = true)
    (hA : 0 ≤ aScaled s z.1 z.2.1 z.2.2)
    (hG : 0 < G) (hFG : (8/3:ℝ)*G ≤ F) :
    0 < aScaled s z.1 z.2.1 z.2.2 * F + bScaled s z.1 z.2.1 z.2.2 * G := by
  have hs2 : (2:ℝ)<s := lt_of_lt_of_le (by norm_num) hs
  have hh := eval_pos_of_passes s hs z hz hp
  rw [eval_scaled s hs2] at hh
  have h0 : (0:ℝ) ≤ s := le_trans (by norm_num) hs
  have h1 : (0:ℝ) ≤ s-1 := sub_nonneg.mpr (le_trans (by norm_num) hs)
  have h2 : (0:ℝ) ≤ s-2 := (sub_pos.mpr hs2).le
  have h : 0 < 8*aScaled s z.1 z.2.1 z.2.2+3*bScaled s z.1 z.2.1 z.2.2 :=
    pos_of_mul_pos_right hh (by positivity)
  have hh' := mul_pos h hG
  have hl := mul_le_mul_of_nonneg_left hFG hA
  linarith

theorem inventory_certificate_gap (s F G : ℝ) (hs : 18 ≤ s) (z : Case)
    (hz : z ∉ special) (hm : z ∈ allCases)
    (hA : 0 ≤ aScaled s z.1 z.2.1 z.2.2)
    (hG : 0 < G) (hFG : (8/3:ℝ)*G ≤ F) :
    0 < aScaled s z.1 z.2.1 z.2.2 * F + bScaled s z.1 z.2.1 z.2.2 * G := by
  exact certificate_gap s F G hs z hz (List.all_eq_true.mp low_collision_polynomials z hm) hA hG hFG

#print axioms eval_cleared
#print axioms eval_scaled
#print axioms certificate_gap
#print axioms inventory_certificate_gap

end XILONAI.LowCollision
