import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace XILONAI.SpecialProfiles

/-- Write s = m+2 throughout. -/
def U (m : ℕ) : ℝ :=
  let s : ℝ := m+2
  let p : ℝ := m+1
  let q : ℝ := m
  s^(m+2) - 2*p^(m+2) + q^(m+2) + s*q^m

theorem canonical_mass (m : ℕ) (hm : 0 < m) :
    let s : ℝ := m+2
    let p : ℝ := m+1
    let q : ℝ := m
    (s^(m+2)-2*p^(m+2)+q^(m+2)) + (s*q^(m+1))/q = U m := by
  dsimp [U]
  have hq : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [pow_succ (m:ℝ) m]
  field_simp [hq]

theorem isolated_mass (m : ℕ) (hm : 0 < m) :
    let s : ℝ := m+2
    let p : ℝ := m+1
    let q : ℝ := m
    s*(s^(m+1)-2*p^(m+1)+q^(m+1)) +
      (2*s*(p^(m+1)-q^(m+1)))/s +
      (s*p*q^m)/s + (s*q^(m+1))/(s*q) = U m := by
  dsimp [U]
  have hq : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs : (m:ℝ)+2 ≠ 0 := by positivity
  simp only [pow_add, pow_one]
  field_simp [hq,hs]
  ring

theorem pendent_mass (m : ℕ) (hm : 0 < m) :
    let s : ℝ := m+2
    let p : ℝ := m+1
    let q : ℝ := m
    (s^(m+2)-s*p^(m+1)-p^(m+2)+p*q^(m+1)) +
      (p^2*q^m)/p + (p*(p^(m+1)-q^(m+1)))/p + q^(m+1)/q = U m := by
  dsimp [U]
  have hq : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hp : (m:ℝ)+1 ≠ 0 := by positivity
  simp only [pow_add, pow_one]
  field_simp [hq,hp]
  ring

/-- In the (01,10) pattern, the extra mass is exactly q^(s-1)/s. -/
theorem crossed_mass (m : ℕ) :
    let s : ℝ := m+2
    let p : ℝ := m+1
    let q : ℝ := m
    let P0 := p^2*q^m
    (s^(m+2)-2*s*p^(m+1)+P0) +
      (2*(s*p^(m+1)-P0))/s + q^m + p*q^m =
      U m + q^(m+1)/s := by
  dsimp [U]
  have hs : (m:ℝ)+2 ≠ 0 := by positivity
  simp only [pow_add, pow_one]
  field_simp [hs]
  ring

/-- The (01,21) pattern and its mirror have the same mass. -/
theorem doubled_mass (m : ℕ) :
    let s : ℝ := m+2
    let p : ℝ := m+1
    let q : ℝ := m
    let P0 := p*(q-1)*q^m
    (s^(m+2) - s*q*p^m - p^(m+2) + P0) +
      2*q^m + (q-1)*q^m = U m + (p^m - 2*q^m) := by
  dsimp [U]
  simp only [pow_add]
  ring

theorem strict_bernoulli_from_two (x : ℝ) (hx : 0 < x) (n : ℕ) :
    1+((n:ℝ)+2)*x < (1+x)^(n+2) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    nlinarith [sq_pos_of_pos hx]
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by omega, pow_succ]
    push_cast
    have h := mul_lt_mul_of_pos_right ih (show 0<1+x by positivity)
    nlinarith [sq_nonneg x, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg x)]

theorem crossed_margin_pos (m : ℕ) (hm : 0 < m) :
    0 < (m:ℝ)^(m+1)/((m:ℝ)+2) := by
  have hh : (0:ℝ) < m := by exact_mod_cast hm
  positivity

theorem doubled_margin_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < ((m:ℝ)+1)^m - 2*(m:ℝ)^m := by
  have hq : (0:ℝ)<m := by exact_mod_cast (show 0 < m by omega)
  have he : m-2+2=m := by omega
  have hn : ((m-2:ℕ):ℝ)+2=m := by exact_mod_cast he
  have h := strict_bernoulli_from_two (1/(m:ℝ)) (by positivity) (m-2)
  rw [he, hn] at h
  have hs : (m:ℝ)*(1/(m:ℝ))=1 := by field_simp
  rw [hs] at h
  have hb : (1:ℝ)+1/m = ((m:ℝ)+1)/m := by field_simp
  rw [hb, div_pow] at h
  exact sub_pos.mpr ((lt_div_iff₀ (pow_pos hq m)).mp (by norm_num at h ⊢; exact h))

#print axioms canonical_mass
#print axioms isolated_mass
#print axioms pendent_mass
#print axioms crossed_mass
#print axioms doubled_mass
#print axioms crossed_margin_pos
#print axioms doubled_margin_pos
end XILONAI.SpecialProfiles
