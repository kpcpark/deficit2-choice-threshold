import LocalBridge
import RationalBounds

namespace XilonLocal
open Finset
open XilonExp (D)
open XilonCoeff (a0 el eu)

/-- Rational counterpart of the analytic majorant. -/
def majorantQ (u : ℚ) : ℚ :=
  (∑ j ∈ range 16, u^j/((j : ℚ)+1)) + u^16/(17*(1-u))

theorem majorant_cast (u : ℚ) : (majorantQ u : ℝ) = XilonLog.majorant 16 (u : ℝ) := by
  unfold majorantQ XilonLog.majorant
  push_cast
  norm_num

def collisionArg (l u : ℚ) : ℚ :=
  let T := (u/(2-u))^2;
  -((2-l)*(u/(2-u)^2)*(1+T/(2*(1-T))))

theorem collisionArg_cast (l u : ℚ) : (collisionArg l u : ℝ) =
    -((2-(l : ℝ))*XilonLog.collisionSlope (u : ℝ)*
      (1+XilonLog.ratioCap (u : ℝ)/(2*(1-XilonLog.ratioCap (u : ℝ))))) := by
  unfold collisionArg XilonLog.collisionSlope XilonLog.ratioCap
  push_cast
  rfl


def cellChecks (l u : ℚ) (i j d v : ℤ) : Prop :=
      let g := majorantQ u
      let r₀ : ℚ := (i : ℚ)/d
      let r₁ : ℚ := (j : ℚ)/d
      let sx := g*(l*r₀)
      let sy := g*(l*(1-r₁))
      let ux := u*r₁-1
      let uy := u*(1-r₀)-1
      let nn := collisionArg l u
      let xl := baseI g*el sx/(D:ℤ)
      let yl := baseI g*el sy/(D:ℤ)
      let xu := eu ux
      let yu := eu uy
      let n := el nn
      ExpDomain (-g) ∧ ExpDomain (-a0*g) ∧
      ExpDomain sx ∧ ExpDomain sy ∧ ExpDomain ux ∧ ExpDomain uy ∧ ExpDomain nn ∧
      0 ≤ baseI g ∧
      0 < xl ∧ xl ≤ xu ∧ xu < (D:ℤ) ∧ 0 < yl ∧ yl ≤ yu ∧ yu < (D:ℤ) ∧ n ≤ (D:ℤ) ∧
      v ≤ XilonCoeff.corner xl yl n i j d ∧ v ≤ XilonCoeff.corner xl yu n i j d ∧
      v ≤ XilonCoeff.corner xu yl n i j d ∧ v ≤ XilonCoeff.corner xu yu n i j d

instance (l u : ℚ) (i j d v : ℤ) : Decidable (cellChecks l u i j d v) := by
  unfold cellChecks ExpDomain
  dsimp only
  infer_instance

variable {ι : Type*} [DecidableEq ι]

/-- Every checked rational cell yields a bound on the actual weight
    difference, for all real masses and ratios within the closed cell. -/
theorem one_cell_sound (R : XilonGreedy.Run ι) (x y : ι → ℝ)
    (a b : ℝ) (t : ℕ) {l u : ℚ} {r : ℝ}
    (i j d v : ℤ)
    (hL : (0 : ℝ) ≤ (l : ℝ)) (hLm : (l : ℝ) ≤ R.peak t)
    (hmU : R.peak t ≤ (u : ℝ)) (hU : (u : ℝ) < 1)
    (hd : 0 < d) (hi : 0 ≤ i) (hj : j ≤ d)
    (hrr₀ : (i : ℝ)/d ≤ r) (hrr₁ : r ≤ (j : ℝ)/d)
    (ha₀ : (16 : ℝ)/25 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (16 : ℝ)/25 ≤ b) (hb₁ : b ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : (∑ i ∈ R.active t, x i) = a) (hys : (∑ i ∈ R.active t, y i) = b)
    (hα : x (R.pick t) = R.peak t*r) (hβ : y (R.pick t) = R.peak t*(1-r))
    (hxl : x (R.left t) = x (R.pick t)/2)
    (hxr : x (R.right t) = x (R.pick t)/2)
    (hyl : y (R.left t) = y (R.pick t)/2)
    (hyr : y (R.right t) = y (R.pick t)/2)
    (hchecks : cellChecks l u i j d v) :
    (R.peak t)^2*((v : ℝ)/(4*(D : ℝ))) ≤ weightAt R x y a b t-weightAt R x y a b (t+1) := by
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have h₀ : 0 ≤ (i : ℝ)/d := div_nonneg (by exact_mod_cast hi) hdR.le
  have h₁ : (j : ℝ)/d ≤ 1 := (div_le_one₀ hdR).2 (by exact_mod_cast hj)
  have H := analytic_core_box R x y a b t hL hLm hmU hU
    h₀ hrr₀ hrr₁ h₁ ha₀ ha₁ hb₀ hb₁ hx hy hxy hxs hys hα hβ
  dsimp only [cellChecks] at hchecks
  dsimp only at H
  obtain ⟨hg,ha,hsx,hsy,hux,huy,hnn,hbase,xl₀,hxx,xu₁,yl₀,hyy,yu₁,hn,
    hll,hlu,hul,huu⟩ := hchecks
  have B := rounded_box hg ha hsx hsy hux huy hnn hbase
    (by simpa [majorant_cast] using H.1)
    (by simpa [majorant_cast] using H.2.1)
    (by simpa only [collisionArg_cast] using H.2.2)
  exact corner_to_actual_loss R x y a b t (by linarith) (by linarith) hx hy hxy
    (hmU.trans_lt hU) hxl hxr hyl hyr (h₀.trans hrr₀) (hrr₁.trans h₁) hα hβ
    _ _ _ _ _ _ _ _ _ hd xl₀ xu₁ hxx yl₀ yu₁ hyy hn
    B.1.1 B.1.2 B.2.1.1 B.2.1.2 B.2.2 hrr₀ hrr₁ hll hlu hul huu

/-- A nonzero global bound at one end bin, checked by kernel reduction. -/
theorem end_bin_example : cellChecks 0 (3/4) 15 16 32 203695 := by
  decide +kernel

#print axioms majorant_cast
#print axioms one_cell_sound
#print axioms end_bin_example
end XilonLocal
