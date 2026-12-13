import Coeff
import Collision

namespace XilonLocal
open XilonExp (D expL expU)
open XilonCoeff (el eu gridFloor a0)
open Finset
open scoped BigOperators

noncomputable def scaled (z : ℤ) : ℝ := (z : ℝ)/(D : ℝ)

theorem rational_exp_bounds (q : ℚ) (hl : -4 ≤ q) (hu : q ≤ 4) :
    scaled (el q) ≤ Real.exp (q : ℝ) ∧ Real.exp (q : ℝ) ≤ scaled (eu q) := by
  have hb : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have hbR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hlR : (-4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hl
  have huR : (q : ℝ) ≤ (4 : ℝ) := by exact_mod_cast hu
  rw [Rat.cast_def] at hlR huR
  have h₁ : -(4*(q.den : ℤ)) ≤ q.num := by
    have H := (le_div_iff₀ hbR).1 hlR
    have H' : -((4:ℝ)*(q.den : ℝ)) ≤ (q.num : ℝ) := by linarith only [H]
    exact_mod_cast H'
  have h₂ : q.num ≤ 4*(q.den : ℤ) := by
    exact_mod_cast (div_le_iff₀ hbR).1 huR
  have hh := XilonExp.wrapper_bounds q.num q.den hb h₁ h₂
  have hd : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  rw [Rat.cast_def]
  constructor
  · apply (div_le_iff₀ hd).2
    simpa [scaled,el,mul_comm] using hh.1
  · apply (le_div_iff₀ hd).2
    simpa [scaled,eu,mul_comm] using hh.2

theorem gridFloor_real (q : ℚ) : (gridFloor q : ℝ) ≤ (q : ℝ) := by
  have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  unfold gridFloor
  rw [Rat.cast_def]
  apply (le_div_iff₀ hd).2
  exact_mod_cast Int.ediv_mul_le q.num (by exact_mod_cast q.den_ne_zero : (q.den : ℤ) ≠ 0)

def baseI (g : ℚ) := min (el (-g)) (gridFloor (a0 * el (-a0*g)))

theorem baseI_sound (g : ℚ)
    (hg₁ : -4 ≤ -g) (hg₂ : -g ≤ 4)
    (hga₁ : -4 ≤ -a0*g) (hga₂ : -a0*g ≤ 4) :
    scaled (baseI g) ≤ XilonLog.base (g : ℝ) (16/25) := by
  have hd : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have leScaled {u v : ℤ} (h : u ≤ v) : scaled u ≤ scaled v :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hd.le
  unfold XilonLog.base
  apply le_min
  · refine (leScaled (min_le_left _ _)).trans ?_
    simpa using (rational_exp_bounds (-g) hg₁ hg₂).1
  · refine (leScaled (min_le_right _ _)).trans ?_
    have hf := div_le_div_of_nonneg_right (gridFloor_real (a0 * el (-a0*g))) hd.le
    push_cast at hf
    have he := (rational_exp_bounds (-a0*g) hga₁ hga₂).1
    have hm := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 16/25)
    have hc : (a0 : ℝ) = 16/25 := by norm_num [a0]
    rw [hc] at hf
    rw [Rat.cast_mul,Rat.cast_neg,hc] at hm
    unfold scaled at hm ⊢
    rw [mul_div_assoc] at hf
    exact hf.trans hm

/-- Outward-rounded lower endpoint for either centre. -/
theorem round_lower (g s : ℚ)
    (hg₁ : -4 ≤ -g) (hg₂ : -g ≤ 4)
    (hga₁ : -4 ≤ -a0*g) (hga₂ : -a0*g ≤ 4)
    (hs₁ : -4 ≤ s) (hs₂ : s ≤ 4) (hbase : 0 ≤ baseI g) :
    scaled (baseI g*el s/(D:ℤ)) ≤
      XilonLog.base (g : ℝ) (16/25)*Real.exp (s : ℝ) :=
  XilonCoeff.scaled_product_sound (baseI g) (el s) _ _ hbase (Int.natCast_nonneg _)
    (baseI_sound g hg₁ hg₂ hga₁ hga₂) (rational_exp_bounds s hs₁ hs₂).1

def ExpDomain (q : ℚ) : Prop := -4 ≤ q ∧ q ≤ 4

/-- All five endpoints of the real box can be replaced simultaneously by
    their outward-rounded integer versions. -/
theorem rounded_box {g sx sy ux uy nn : ℚ} {X Y N : ℝ}
    (hg : ExpDomain (-g)) (ha : ExpDomain (-a0*g))
    (hsx : ExpDomain sx) (hsy : ExpDomain sy) (hux : ExpDomain ux)
    (huy : ExpDomain uy) (hnn : ExpDomain nn) (hbase : 0 ≤ baseI g)
    (hX : XilonLog.base (g : ℝ) (16/25)*Real.exp (sx : ℝ) ≤ X ∧ X ≤ Real.exp (ux : ℝ))
    (hY : XilonLog.base (g : ℝ) (16/25)*Real.exp (sy : ℝ) ≤ Y ∧ Y ≤ Real.exp (uy : ℝ))
    (hN : Real.exp (nn : ℝ) ≤ N) :
    (scaled (baseI g*el sx/(D:ℤ)) ≤ X ∧ X ≤ scaled (eu ux)) ∧
    (scaled (baseI g*el sy/(D:ℤ)) ≤ Y ∧ Y ≤ scaled (eu uy)) ∧ scaled (el nn) ≤ N :=
  ⟨⟨(round_lower g sx hg.1 hg.2 ha.1 ha.2 hsx.1 hsx.2 hbase).trans hX.1,
      hX.2.trans (rational_exp_bounds ux hux.1 hux.2).2⟩,
    ⟨(round_lower g sy hg.1 hg.2 ha.1 ha.2 hsy.1 hsy.2 hbase).trans hY.1,
      hY.2.trans (rational_exp_bounds uy huy.1 huy.2).2⟩,
    (rational_exp_bounds nn hnn.1 hnn.2).1.trans hN⟩

#print axioms rational_exp_bounds
#print axioms baseI_sound
#print axioms round_lower
#print axioms rounded_box
end XilonLocal
