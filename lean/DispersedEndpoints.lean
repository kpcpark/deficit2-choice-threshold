import CanonicalEnvelope
import SplitAlgebra

namespace XilonDispersed

noncomputable def A : ℝ := 859/500
noncomputable def B (h : ℝ) : ℝ := 1/(2*(1-h)^2)
noncomputable def endpoint (x h H : ℝ) : ℝ :=
  (XilonEnvelope.J x+B h)/H+B h*(2*x+H*x^2)+(A/2)*H*x^2

private theorem secant_inv {l u p : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    1/((1-p)*l+p*u) ≤ (1-p)/l+p/u := by
  let z := (1-p)*l+p*u
  have h₀ : 0 ≤ 1-p := sub_nonneg.mpr hp₁
  have hz : 0 < z := by
    by_cases h : p=0
    · simpa [z,h] using hl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ hl.le) (mul_pos (lt_of_le_of_ne hp₀ (Ne.symm h)) hu)
  change 1/z ≤ _
  apply (div_le_iff₀ hz).2
  have he : (((1-p)/l+p/u)*z-1)*(l*u) = p*(1-p)*(u-l)^2 := by
    dsimp [z]
    field_simp [hl.ne',hu.ne']
    <;> ring
  have H := mul_nonneg (mul_nonneg hp₀ h₀) (sq_nonneg (u-l))
  have HH : 0 ≤ (((1-p)/l+p/u)*z-1)*(l*u) := he ▸ H
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left HH (mul_pos hl hu))

/-- The maximum of the dispersed test over the entire interval lies at
    an endpoint. This does not rely on sampling H. -/
theorem between {x h l u H : ℝ} (hx : 0 ≤ x) (hh : h < 1)
    (hl : 0 < l) (hlH : l ≤ H) (hHu : H ≤ u) (hx₂ : x < 1/2)
    (ha : endpoint x h l < A) (hb : endpoint x h u < A) : endpoint x h H < A := by
  obtain ⟨p,hp₀,hp₁,hH⟩ := XILONAI.SplitAlgebra.interval_parameter hlH hHu
  have hJ : 0 ≤ XilonEnvelope.J x := by unfold XilonEnvelope.J; positivity
  have hB : 0 ≤ B h := by unfold B; positivity
  have hrec := secant_inv hl (hl.trans_le (hlH.trans hHu)) hp₀ hp₁
  rw [← hH] at hrec
  have hc := mul_le_mul_of_nonneg_left hrec (add_nonneg hJ hB)
  have he : endpoint x h H ≤ (1-p)*endpoint x h l+p*endpoint x h u := by
    calc
      _ = (XilonEnvelope.J x+B h)*(1/H) + B h*(2*x+H*x^2)+(A/2)*H*x^2 := by
        unfold endpoint
        ring
      _ ≤ (XilonEnvelope.J x+B h)*((1-p)/l+p/u)+ B h*(2*x+H*x^2)+(A/2)*H*x^2 :=
        add_le_add (add_le_add hc le_rfl) le_rfl
      _ = _ := by unfold endpoint; rw [hH]; ring
  apply he.trans_lt
  by_cases hp : p=0
  · simpa [hp] using ha
  have H₁ := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hp₁)
  have H₂ := mul_lt_mul_of_pos_left hb (lt_of_le_of_ne hp₀ (Ne.symm hp))
  linarith only [H₁,H₂]

def endpointQ (x h H : ℚ) : ℚ :=
  let j := (3+x)/(2*(1-2*x)^2)
  let b := 1/(2*(1-h)^2)
  (j+b)/H+b*(2*x+H*x^2)+(859/500/2)*H*x^2

theorem cast_endpoint (x h H : ℚ) :
    (endpointQ x h H : ℝ) = endpoint (x:ℝ) (h:ℝ) (H:ℝ) := by
  unfold endpointQ endpoint A B XilonEnvelope.J
  push_cast
  norm_num

def cap (s : ℕ) : ℕ :=
  if s=18 ∨ s=20 then 9+if s=20 then 1 else 0
  else if s=19 ∨ s=21 then 10+if s=21 then 1 else 0
  else if s=22 then 11 else (517*s)/1000

def upper (s : ℕ) : ℕ :=
  if s ≤ 22 then
    let m := cap s
    (s/m)*(m*(m-1))+(s%m)*(s%m-1)
  else cap s*s

theorem finite_endpoints :
    ∀ i : Fin 10, let s := 18+i.val
      endpointQ (1/(s:ℚ)) ((cap s:ℚ)/s) 4 < 859/500 ∧
      endpointQ (1/(s:ℚ)) ((cap s:ℚ)/s) (upper s) < 859/500 := by decide +kernel

theorem finite_convex (i : Fin 10) {H : ℝ} (h₄ : 4 ≤ H) (hH : H ≤ (upper (18+i.val):ℝ)) :
    endpoint (1/((18+i.val:ℕ):ℝ)) ((cap (18+i.val):ℝ)/((18+i.val:ℕ):ℝ)) H < A := by
  let s := 18+i.val
  have hs : (18:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show 18 ≤ s by omega)
  have hc : ∀ i : Fin 10, cap (18+i.val) < 18+i.val := by decide +kernel
  have hc' : (cap s:ℝ) < (s:ℝ) := by exact_mod_cast hc i
  have hs₀ : (0:ℝ) < (s:ℝ) := by linarith
  have h₁ := (Rat.cast_lt (K:=ℝ)).2 (finite_endpoints i).1
  have h₂ := (Rat.cast_lt (K:=ℝ)).2 (finite_endpoints i).2
  rw [cast_endpoint] at h₁ h₂
  push_cast at h₁ h₂
  have he : (s:ℝ) = 18+(i.val:ℝ) := by dsimp [s]; push_cast; norm_num
  rw [← he] at h₁ h₂
  exact between (div_nonneg (by norm_num) hs₀.le) ((div_lt_one₀ hs₀).2 hc')
    (by norm_num) h₄ hH (by apply (div_lt_iff₀ hs₀).2; linarith) h₁ h₂

private theorem J_mono {x X : ℝ} (hx : 0 ≤ x) (h : x ≤ X) (hX : X < 1/2) :
    XilonEnvelope.J x ≤ XilonEnvelope.J X := by
  unfold XilonEnvelope.J
  have hX₀ := hx.trans h
  have hq : (1-2*X)^2 ≤ (1-2*x)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    _ ≤ (3+X)/(2*(1-2*x)^2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by norm_num) (pow_pos (by linarith) _))
      (mul_le_mul_of_nonneg_left hq (by norm_num))

/-- All sizes beyond 27 are covered by the same two rational comparisons
    at x=1/28, using Hmax=h/x². -/
theorem large_convex {x H : ℝ} (hx : 0 < x) (hx₂ : x ≤ 1/28)
    (h₄ : 4 ≤ H) (hH : H ≤ (517:ℝ)/1000/x^2) :
    endpoint x (517/1000) H < A := by
  let h : ℝ := 517/1000
  let X : ℝ := 1/28
  change x ≤ X at hx₂
  have h₀ : 0 < h := by norm_num [h]
  have h₁ : h < 1 := by norm_num [h]
  have hX : X < 1/2 := by norm_num [X]
  have hj := J_mono hx.le hx₂ hX
  have hb : 0 ≤ B h := by unfold B; positivity
  have ha : 0 ≤ A/2 := by norm_num [A]
  have hs := pow_le_pow_left₀ hx.le hx₂ 2
  have hJ₀ : 0 ≤ XilonEnvelope.J x+B h := by unfold XilonEnvelope.J B; positivity
  have hJ₁ : 0 ≤ XilonEnvelope.J X+B h := by
    exact hJ₀.trans (add_le_add hj le_rfl)
  have h₁q : endpointQ (1/28) (517/1000) 4 < 859/500 := by decide +kernel
  have h₂q : endpointQ (1/28) (517/1000) ((517/1000)/(1/28)^2) < 859/500 := by decide +kernel
  have h₁r := (Rat.cast_lt (K:=ℝ)).2 h₁q
  have h₂r := (Rat.cast_lt (K:=ℝ)).2 h₂q
  rw [cast_endpoint] at h₁r h₂r
  push_cast at h₁r h₂r
  have hleft : endpoint x h 4 ≤ endpoint X h 4 := by
    unfold endpoint
    have H₁ := div_le_div_of_nonneg_right (add_le_add hj (le_refl (B h))) (by norm_num : (0:ℝ) ≤ 4)
    have H₂ := mul_le_mul_of_nonneg_left (show 2*x+4*x^2 ≤ 2*X+4*X^2 by linarith only [hx₂,hs]) hb
    have H₃ := mul_le_mul_of_nonneg_left hs (mul_nonneg ha (by norm_num : (0:ℝ) ≤ 4))
    exact add_le_add (add_le_add H₁ H₂) H₃
  have expand (u : ℝ) (hu : 0 < u) :
      endpoint u h (h/u^2) = (XilonEnvelope.J u+B h)*u^2/h+B h*(2*u+h)+(A/2)*h := by
    unfold endpoint
    field_simp [h₀.ne',hu.ne']
    <;> ring
  have hright : endpoint x h (h/x^2) ≤ endpoint X h (h/X^2) := by
    rw [expand x hx,expand X (by norm_num [X])]
    have H₁ := div_le_div_of_nonneg_right
      (mul_le_mul (add_le_add hj le_rfl) hs (sq_nonneg x) hJ₁) h₀.le
    have H₂ := mul_le_mul_of_nonneg_left (show 2*x+h ≤ 2*X+h by linarith only [hx₂]) hb
    exact add_le_add (add_le_add H₁ H₂) le_rfl
  exact between hx.le h₁ (by norm_num) h₄ hH (hx₂.trans_lt hX)
    (hleft.trans_lt h₁r) (hright.trans_lt h₂r)

#print axioms between
#print axioms finite_convex
#print axioms large_convex
end XilonDispersed
