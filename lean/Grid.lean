import EnergyMargins
import Bridge

namespace XilonGrid
open Finset
open scoped BigOperators
open XILONAI.Energy (Row)

inductive Band
  | children | s18 | s19 | s20 | s21 | s22 | s23plus
  deriving DecidableEq, Repr

def lo : Band → ℚ
  | .children => 3/8
  | .s18 => 5/9
  | .s19 => 11/19
  | .s20 => 11/20
  | .s21 => 4/7
  | .s22 => 6/11
  | .s23plus => 517/1000

def groups : Band → ℕ
  | .children => 2
  | _ => 1

def required : Band → ℕ
  | .children | .s18 => 1404832
  | .s19 => 1324753
  | .s20 => 1253315
  | .s21 => 1189190
  | .s22 => 1131310
  | .s23plus => 1110709

def rows : Band → List Row
  | .children => XILONAI.Energy.children
  | .s18 => XILONAI.Energy.s18
  | .s19 => XILONAI.Energy.s19
  | .s20 => XILONAI.Energy.s20
  | .s21 => XILONAI.Energy.s21
  | .s22 => XILONAI.Energy.s22
  | .s23plus => XILONAI.Energy.s23plus

def point (b : Band) (i : ℕ) : ℚ := lo b + (3/4-lo b)*(i : ℚ)/32

def term (b : Band) (i : Fin 32) (j : Fin 9) : ℕ :=
  (((rows b)[i.val]?.getD (0,0,[])).2.2[j.val]?).getD 0

def coeff (b : Band) (i : Fin 32) (j : Fin 9) : ℚ := (term b i j : ℚ)/40000000

def gain (b : Band) (i : Fin 32) : ℚ :=
  (groups b : ℚ) * ((point b i.val)^2*(∑ j : Fin 9, coeff b i j/(2:ℚ)^j.val))

def target (b : Band) : ℚ := (required b : ℚ)/100000000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem grid_enough (b : Band) : ∀ i : Fin 32, target b < gain b i := by
  cases b <;> decide +kernel

theorem positive_grid (b : Band) : ∀ (i : Fin 32) (j : Fin 9), 0 < term b i j := by
  cases b <;> decide +kernel

theorem row_points (b : Band) : ∀ (i : Fin 32),
    let r := (rows b)[i.val]?.getD (0,0,[])
    ((r.1 : ℚ)/r.2.1 = point b i.val) ∧ r.2.2.length = 9 := by
  cases b <;> decide +kernel

theorem lo_ok (b : Band) : 0 < lo b ∧ lo b < 3/4 := by
  cases b <;> decide +kernel

private theorem adjacent_cover {f : ℕ → ℝ} (m : ℝ) (n : ℕ) (hl : f 0 ≤ m)
    (hu : m ≤ f n) (hn : 0 < n) :
    ∃ i < n, f i ≤ m ∧ m ≤ f (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨0, by decide, hl, hu⟩
    | succ k =>
      by_cases h : m ≤ f (k+1)
      · obtain ⟨i,hi,h1,h2⟩ := ih h (Nat.succ_pos k)
        exact ⟨i,hi.trans (Nat.lt_succ_self _),h1,h2⟩
      · exact ⟨k+1,Nat.lt_succ_self _,le_of_not_ge h,hu⟩

/-- The certificate covers all real starting masses, not just grid points. -/
theorem grid_covers (b : Band) (m : ℝ) (hl : (lo b : ℝ) ≤ m) (hu : m ≤ 3/4) :
    ∃ i : Fin 32, (point b i.val : ℝ) ≤ m ∧ m ≤ (point b (i.val+1) : ℝ) := by
  have h₀ : point b 0 = lo b := by simp [point]
  have h₃₂ : point b 32 = 3/4 := by unfold point; push_cast; ring
  obtain ⟨i,hi,h1,h2⟩ := adjacent_cover (f := fun i => (point b i : ℝ)) m 32
    (by simpa only [h₀] using hl) (by simpa [h₃₂] using hu) (by decide)
  exact ⟨⟨i,hi⟩,h1,h2⟩

theorem gain_real (b : Band) (i : Fin 32) :
    (target b : ℝ) <
      (groups b : ℝ)*((point b i.val : ℝ)^2*
        (∑ j : Fin 9, (coeff b i j : ℝ)/(2:ℝ)^j.val)) := by
  have h : (target b : ℝ) < (gain b i : ℝ) := by exact_mod_cast grid_enough b i
  simpa [gain] using h

/-- Select the right real box and pass its proven strict integer margin into
    the greedy contradiction. The local loss hypothesis is deliberately
    stated as the remaining interface to the analytic/rounding certificate. -/
theorem no_candidate_on_grid {ι : Type*} [DecidableEq ι] (R : XilonGreedy.Run ι)
    (hF : R.Fresh) {start : ℕ} (band : Band) (roots : Fin (groups band) ↪ ι)
    (m : ℝ) (hm₀ : (lo band : ℝ) ≤ m) (hm₁ : m ≤ 3/4)
    (hi : ∀ i, roots i ∈ R.active start)
    (hmass : ∀ i, R.mass (roots i) = m)
    (x y : ι → ℝ) (a b F : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : ∀ t, (∑ i ∈ R.active t, x i) = a)
    (hys : ∀ t, (∑ i ∈ R.active t, y i) = b)
    (hmono : ∀ t, R.reducedWeight x y a b (t+1) ≤ R.reducedWeight x y a b t)
    (hlocal : ∀ (i : Fin 32) (j : Fin 9) (t : ℕ),
      (point band i.val : ℝ)/(2:ℝ)^j.val ≤ R.peak t →
      R.peak t ≤ (point band (i.val+1) : ℝ)/(2:ℝ)^j.val →
      (R.peak t)^2*(coeff band i j : ℝ) ≤
        R.reducedWeight x y a b t-R.reducedWeight x y a b (t+1))
    (hthreshold : F-(1-Real.exp (-1))^2 ≤ (target band : ℝ)) :
    F < R.reducedWeight x y a b 0 := by
  obtain ⟨i,hl,hr⟩ := grid_covers band m hm₀ hm₁
  have hlo : (0:ℝ) < (lo band : ℝ) := by exact_mod_cast (lo_ok band).1
  have hL : 0 ≤ (point band i.val : ℝ) := by
    have H : 0 ≤ point band i.val := by
      unfold point
      exact add_nonneg (lo_ok band).1.le
        (div_nonneg (mul_nonneg (sub_nonneg.mpr (lo_ok band).2.le) (Nat.cast_nonneg _)) (by norm_num))
    exact_mod_cast H
  have hp (k) : 0 < R.mass (roots k) := by rw [hmass]; exact hlo.trans_le hm₀
  refine R.no_candidate_of_gain hF roots hi hp hL (fun k => by rw [hmass]; exact hl)
    (fun j => (coeff band i j : ℝ)) (fun j => by
      have hh : 0 ≤ coeff band i j := by unfold coeff; positivity
      exact_mod_cast hh)
    x y a b F hx hy hxy hxs hys hmono ?_ (hthreshold.trans_lt (gain_real band i))
  intro k j p
  dsimp only
  apply hlocal i j
  · rw [R.time_mass (hi k) (hp k),List.length_ofFn,hmass]
    exact div_le_div_of_nonneg_right hl (by positivity)
  · rw [R.time_mass (hi k) (hp k),List.length_ofFn,hmass]
    exact div_le_div_of_nonneg_right hr (by positivity)

#print axioms grid_enough
#print axioms positive_grid
#print axioms grid_covers
#print axioms no_candidate_on_grid
end XilonGrid
