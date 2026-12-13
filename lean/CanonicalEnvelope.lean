import Envelope

namespace XilonEnvelope
open XilonGrid XILONAI.Energy

/-- Monotonicity of the analytic envelope in both arguments on the needed box.
    In particular y(1-y) is increasing only up to 1/2. -/
theorem bound_mono {y Y x X : ℝ} (hy : 0 ≤ y) (hyY : y ≤ Y) (hY : Y ≤ 1/2)
    (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X < 1/2) :
    bound y x ≤ bound Y X := by
  have hY₀ := hy.trans hyY
  have hX₀ := hx.trans hxX
  have hp0 : 0 ≤ y*(1-y) := mul_nonneg hy (by linarith)
  have hp : y*(1-y) ≤ Y*(1-Y) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hyY) (show 0 ≤ 1-Y-y by linarith)]
  have hs : x/(1-x) ≤ X/(1-X) :=
    ((div_le_div_iff₀ (by linarith : 0 < 1-x) (by linarith : 0 < 1-X)).2
    (by nlinarith only [hxX]))
  have hq : (1-2*X)^2 ≤ (1-2*x)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hq' : (1-X)^2 ≤ (1-x)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hj : J x ≤ J X := by
    unfold J
    calc
      _ ≤ (3+X)/(2*(1-2*x)^2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by norm_num) (pow_pos (by linarith) _))
        (mul_le_mul_of_nonneg_left hq (by norm_num))
  have hr : 1/(4*(1-x)^2) ≤ 1/(4*(1-X)^2) :=
    div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (by norm_num) (pow_pos (by linarith) _))
      (mul_le_mul_of_nonneg_left hq' (by norm_num))
  have hx1 : 0 < 1-x := by linarith
  have hj0 : 0 ≤ J x := by unfold J; positivity
  have hsum : 0 ≤ J x+1/(4*(1-x)^2) := add_nonneg hj0 (by positivity)
  have hfirst := mul_le_mul hp hs (div_nonneg hx hx1.le)
    (mul_nonneg hY₀ (by linarith))
  have hpow := mul_le_mul (pow_le_pow_left₀ hy hyY 2) (pow_le_pow_left₀ hx hxX 2)
    (sq_nonneg _) (sq_nonneg _)
  have hsecond := mul_le_mul hpow (add_le_add hj hr) hsum (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact add_le_add hfirst hsecond

/-- Translate the exact integer definition into the normalized real formula,
    when the natural subtraction does not truncate. -/
theorem normalized_identity (s : ℕ) (hs : 3 ≤ s)
    (hsub : 2*(s-1)^s ≤ s^s+(s-2)^s+s*(s-2)^(s-2)) :
    let x := 1/(s:ℝ)
    let f := (1-x)^s
    let q := 1-2*x
    (normalizedCanonical s : ℝ) = 1-2*f+q^s*(1+x/q^2) := by
  let S : ℝ := s
  let x : ℝ := 1/S
  let q := 1-2*x
  have hsR : (3:ℝ) ≤ S := by dsimp [S]; exact_mod_cast hs
  have hs₀ : 0 < S := by linarith
  have hs₂ : 0 < S-2 := by linarith
  have hq : (S-2)/S = q := by
    dsimp [q,x]
    rw [sub_div,div_self hs₀.ne']
    ring
  have hq' : 0 < q := hq ▸ div_pos hs₂ hs₀
  have hf : (S-1)/S = 1-x := by
    dsimp [x]
    rw [sub_div,div_self hs₀.ne']
  have h3 : S*(S-2)^(s-2)/S^s = q^s*(x/q^2) := by
    rw [pow_sub₀ _ hs₂.ne' (by omega : 2 ≤ s), ← hq, div_pow]
    dsimp [x]
    rw [div_pow]
    field_simp [hs₀.ne',hs₂.ne']
    <;> ring
  change (normalizedCanonical s : ℝ) = 1-2*(1-x)^s+q^s*(1+x/q^2)
  unfold normalizedCanonical canonical
  push_cast [Nat.cast_sub hsub, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 2 ≤ s)]
  change (S^s+(S-2)^s+S*(S-2)^(s-2)-2*(S-1)^s)/S^s = _
  rw [sub_div,add_div,add_div,div_self (pow_ne_zero _ hs₀.ne'),h3,
      ← div_pow (S-2) S s, hq, mul_div_assoc, ← div_pow (S-1) S s, hf]
  ring

theorem uniform_canonical (s : ℕ) (hs : 23 ≤ s) :
    (normalizedCanonical s : ℝ)-(1-Real.exp (-1))^2 ≤
      (XILONAI.Energy.restReq : ℝ) := by
  let y := Real.exp (-1)
  let Y : ℝ := 36787944118/100000000000
  let x : ℝ := 1/(s:ℝ)
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hyY : y ≤ Y := by
    have H := XilonExp.inverse_e_bounds.2.le
    norm_num [y,Y] at H ⊢
    exact H
  have hY : Y ≤ 1/2 := by norm_num [Y]
  have hsR : (23:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < (s:ℝ) := by linarith
  have hx₀ : 0 ≤ x := div_nonneg (by norm_num) hs₀.le
  have hx : x ≤ 1/23 := by
    dsimp [x]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsR
  have hsx : (s:ℝ)*x = 1 := by dsimp [x]; field_simp [hs₀.ne']
  have hmono := bound_mono hy hyY hY hx₀ hx (by norm_num)
  have he : bound Y (1/23) = (XILONAI.Energy.restReq : ℝ) := by
    unfold bound J XILONAI.Energy.restReq XILONAI.Energy.yUp Y
    push_cast
    ring
  rw [he] at hmono
  by_cases h : 2*(s-1)^s ≤ s^s+(s-2)^s+s*(s-2)^(s-2)
  · have H := normalized_identity s (by omega : 3 ≤ s) h
    change (normalizedCanonical s : ℝ) = 1-2*(1-x)^s+(1-2*x)^s*(1+x/(1-2*x)^2) at H
    rw [H]
    exact (uniform_real_gap s hx₀ (hx.trans_lt (by norm_num)) hsx).trans hmono
  · have hz : canonical s = 0 := by unfold canonical; exact Nat.sub_eq_zero_of_le (le_of_not_ge h)
    have hpos : (0 : ℝ) ≤ (XILONAI.Energy.restReq : ℝ) := by
      exact_mod_cast (show 0 ≤ XILONAI.Energy.restReq by decide +kernel)
    simp only [normalizedCanonical,hz,Nat.cast_zero,zero_div,Rat.cast_zero,zero_sub]
    exact (neg_nonpos.mpr (sq_nonneg _)).trans hpos

#print axioms bound_mono
#print axioms normalized_identity
#print axioms uniform_canonical
end XilonEnvelope
