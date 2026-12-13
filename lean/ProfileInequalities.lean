import GeometryInventory
import Mathlib.Algebra.Order.Ring.Pow

namespace XILONAI.LowCollision
open Finset

private theorem factor_bound (s : ℝ) (hs : 1 < s) (n : ℕ) :
    s - n ≤ s * ((s-1)/s)^n := by
  have hp : 0 < s := by linarith
  have h : (-2:ℝ) ≤ -1/s := by
    apply (le_div_iff₀ hp).2
    linarith
  calc
    s - n = s * (1 + (n:ℝ)*((-1)/s)) := by field_simp [hp.ne']; ring
    _ ≤ s * (1 + (-1)/s)^n := mul_le_mul_of_nonneg_left (one_add_mul_le_pow h n) hp.le
    _ = _ := by congr 2; field_simp [hp.ne']; ring

private theorem balanced_prod (s : ℝ) (hs : 1 < s) (l : List ℕ)
    (hu : ∀ n ∈ l, (n:ℝ) ≤ s) :
    (l.map (fun n : ℕ => s - n)).prod ≤
    s^l.length * ((s-1)/s)^l.sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    have hn : (n:ℝ) ≤ s := hu n (by simp)
    have h := ih (fun m hm => hu m (by simp [hm]))
    have hprod : 0 ≤ (l.map (fun n : ℕ => s - n)).prod := by
      apply List.prod_nonneg
      intro b hb
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
      exact sub_nonneg.mpr (hu m (by simp [hm]))
    have hbase : 0 ≤ (s-1)/s := div_nonneg (by linarith) (by linarith)
    have mulh := mul_le_mul (factor_bound s hs n) h hprod
      (mul_nonneg (by linarith) (pow_nonneg hbase n))
    simpa [List.sum_cons, pow_succ, pow_add, mul_assoc, mul_comm, mul_left_comm] using mulh

private theorem marginal_bound (s : ℝ) (hs : 1<s) (r : List Row) (f : Row → ℕ)
    (d : ℕ) (hbal : rowSum f r + d = r.length) (hsize : (r.length:ℝ) ≤ s) :
    (s-d)*lintProd s r f ≤ s*(s-1)^r.length := by
  have hb : (d :: r.map f).sum = r.length := by
    change d + rowSum f r = r.length
    omega
  have H := balanced_prod s hs (d :: r.map f) (fun n hn =>
    (show (n:ℝ) ≤ (r.length:ℝ) by exact_mod_cast
      (show n ≤ r.length by simpa only [hb] using List.le_sum_of_mem hn)).trans hsize)
  rw [hb] at H
  simp only [List.length_cons, List.length_map, List.map_cons, List.prod_cons, List.map_map,
    Function.comp_def] at H
  rw [div_pow, pow_succ] at H
  have hne : s ^ r.length ≠ 0 := by positivity
  convert H using 1
  · rfl
  · field_simp

theorem aScaled_nonneg (s : ℝ) (hs : 1<s) (r : List Row) (d e : ℕ)
    (hbal₁ : rowSum Prod.fst r + d = r.length)
    (hbal₂ : rowSum Prod.snd r + e = r.length) (hsize : (r.length:ℝ) ≤ s) :
    0 ≤ aScaled s d e r := by
  have h₁ := marginal_bound s hs r Prod.fst d hbal₁ hsize
  have h₂ := marginal_bound s hs r Prod.snd e hbal₂ hsize
  unfold aScaled
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem cubic_lower (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 2 ≤ n) :
    1 + (n:ℝ)*x + (n:ℝ)*((n:ℝ)-1)*x^2/2 +
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*x^3/6 ≤ (1+x)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have hnr : (2:ℝ) ≤ n := by exact_mod_cast h
      have hh := mul_le_mul_of_nonneg_right (ih h) (show 0 ≤ 1+x by positivity)
      rw [←pow_succ] at hh
      push_cast
      have hn₀ : (0:ℝ) ≤ (n:ℝ) := by positivity
      have hn₁ : (0:ℝ) ≤ (n:ℝ)-1 := by linarith
      have hn₂ : (0:ℝ) ≤ (n:ℝ)-2 := by linarith
      have hterm : 0 ≤ (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*x^4 := by positivity
      linarith only [hh,hterm]
    · have h' : n=1 := by omega
      subst n
      norm_num
      ring_nf
      rfl

theorem canonical_ratio (s : ℕ) (hs : 3 ≤ s) :
    (8/3:ℝ)*(1-2/(s:ℝ))^s ≤ (1-1/(s:ℝ))^s := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (0:ℝ) < (s:ℝ)-2 := by linarith
  have hs₀ : (0:ℝ) < s := by linarith
  let x : ℝ := 1/((s:ℝ)-2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h1 : 1 ≤ (s:ℝ)*x := by
    dsimp [x]; rw [mul_one_div]; apply (le_div_iff₀ h₂).2; linarith
  have h2 : 1 ≤ ((s:ℝ)-1)*x := by
    dsimp [x]; rw [mul_one_div]; apply (le_div_iff₀ h₂).2; linarith
  have h3 : ((s:ℝ)-2)*x = 1 := by dsimp [x]; field_simp
  have hh2 := mul_le_mul h1 h2 (by norm_num) (by positivity : 0 ≤ (s:ℝ)*x)
  have hh3 := mul_le_mul_of_nonneg_right hh2 (show 0 ≤ ((s:ℝ)-2)*x by positivity)
  have hh3' : 1 ≤ ((s:ℝ)*x*(((s:ℝ)-1)*x))*(((s:ℝ)-2)*x) := by
    simpa [h3] using hh2
  have hbound := cubic_lower x hx s (by omega)
  have hh : (8/3:ℝ) ≤ (1+x)^s := by linarith only [h1,hh2,hh3',hbound]
  have hfactor : (1+x)*(1-2/(s:ℝ)) = 1-1/(s:ℝ) := by
    dsimp [x]
    field_simp
    ring
  have hnon : 0 ≤ 1-2/(s:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hs₀).2 (by linarith))
  have H := mul_le_mul_of_nonneg_right hh (pow_nonneg hnon s)
  rwa [←mul_pow,hfactor] at H

#print axioms aScaled_nonneg
#print axioms canonical_ratio
end XILONAI.LowCollision
