import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum
namespace XILONAI
namespace SplitAlgebra
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def q (X Y n r : R) : R :=
  X * (1 - Y) * r^2 + Y * (1 - X) * (1 - r)^2 -
    2 * (1 - n) * X * Y * r * (1 - r)

-- Four corner checks cover the entire rectangle; r and n stay fixed.
omit [LinearOrder R] [IsStrictOrderedRing R] in theorem interpolate_XY (xl xu yl yu a b n r : R) :
    q ((1-a)*xl+a*xu) ((1-b)*yl+b*yu) n r =
      (1-a)*(1-b)*q xl yl n r + (1-a)*b*q xl yu n r +
      a*(1-b)*q xu yl n r + a*b*q xu yu n r := by
  unfold q
  ring

theorem corner_lower_bound
    (xl xu yl yu a b n r c : R)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hll : c ≤ q xl yl n r) (hlu : c ≤ q xl yu n r)
    (hul : c ≤ q xu yl n r) (huu : c ≤ q xu yu n r) :
    c ≤ q ((1-a)*xl+a*xu) ((1-b)*yl+b*yu) n r := by
  rw [interpolate_XY]
  have ha : 0 ≤ 1-a := sub_nonneg.mpr ha1
  have hb : 0 ≤ 1-b := sub_nonneg.mpr hb1
  calc
    c = (1-a)*(1-b)*c + (1-a)*b*c + a*(1-b)*c + a*b*c := by ring
    _ ≤ _ := add_le_add
      (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hll (mul_nonneg ha hb))
                    (mul_le_mul_of_nonneg_left hlu (mul_nonneg ha hb0)))
        (mul_le_mul_of_nonneg_left hul (mul_nonneg ha0 hb)))
      (mul_le_mul_of_nonneg_left huu (mul_nonneg ha0 hb0))

def polar (A B C l u : R) : R :=
  A*l*u+B*(1-l)*(1-u)-C*(l*(1-u)+u*(1-l))

-- Bernstein weights produce a lower bound for all ratios in a subinterval.
omit [LinearOrder R] [IsStrictOrderedRing R] in theorem bernstein_identity (A B C l u z : R) :
    polar A B C ((1-z)*l+z*u) ((1-z)*l+z*u) =
      (1-z)^2*polar A B C l l + 2*z*(1-z)*polar A B C l u +
      z^2*polar A B C u u := by
  unfold polar
  ring

theorem bernstein_lower_bound
    (A B C l u z c : R) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (h0 : c ≤ polar A B C l l) (h1 : c ≤ polar A B C l u)
    (h2 : c ≤ polar A B C u u) :
    c ≤ polar A B C ((1-z)*l+z*u) ((1-z)*l+z*u) := by
  rw [bernstein_identity]
  have h : 0 ≤ 2*z*(1-z) :=
    mul_nonneg (mul_nonneg (by norm_num) hz0) (sub_nonneg.mpr hz1)
  calc
    c = (1-z)^2*c + 2*z*(1-z)*c + z^2*c := by ring
    _ ≤ _ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left h0 (sq_nonneg _))
                  (mul_le_mul_of_nonneg_left h1 h))
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

omit [LinearOrder R] [IsStrictOrderedRing R] in theorem vertex_identity (A B C r : R) :
    (A+B+2*C)*(A*r^2+B*(1-r)^2-2*C*r*(1-r)) =
    ((A+B+2*C)*r-(B+C))^2 + (A*B-C^2) := by ring

-- The zero-collision factor can only improve the splitting bound.
theorem zero_collision_monotone (X Y n n' r : R)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hr' : r ≤ 1) (hn : n ≤ n') :
    q X Y n r ≤ q X Y n' r := by
  have hpos : 0 ≤ 2*(n'-n)*X*Y*r*(1-r) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hn)) hx) hy) hr)
      (sub_nonneg.mpr hr')
  have heq : q X Y n' r - q X Y n r = 2*(n'-n)*X*Y*r*(1-r) := by
    unfold q
    ring
  apply sub_nonneg.mp
  rw [heq]
  exact hpos

#print axioms corner_lower_bound
#print axioms bernstein_lower_bound
#print axioms vertex_identity
#print axioms zero_collision_monotone

end SplitAlgebra
end XILONAI

namespace XILONAI.SplitAlgebra
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem interval_parameter {l x u : F} (hl : l ≤ x) (hu : x ≤ u) :
    ∃ z, 0 ≤ z ∧ z ≤ 1 ∧ x = (1-z)*l+z*u := by
  by_cases hh : l = u
  · have hx : x = l := le_antisymm (hh ▸ hu) hl
    exact ⟨0, le_rfl, zero_le_one, by simpa using hx⟩
  · have hd : 0 < u-l := sub_pos.mpr (lt_of_le_of_ne (le_trans hl hu) hh)
    refine ⟨(x-l)/(u-l), div_nonneg (sub_nonneg.mpr hl) hd.le,
      (div_le_one₀ hd).2 (sub_le_sub_right hu l), ?_⟩
    calc
      x = l+(x-l) := by ring
      _ = l+((x-l)/(u-l))*(u-l) := by rw [div_mul_cancel₀ _ hd.ne']
      _ = (1-(x-l)/(u-l))*l+(x-l)/(u-l)*u := by ring

theorem rectangle_contains_no_lower_value
    {xl xu x yl yu y n r c : F}
    (hxl : xl ≤ x) (hxu : x ≤ xu) (hyl : yl ≤ y) (hyu : y ≤ yu)
    (hll : c ≤ q xl yl n r) (hlu : c ≤ q xl yu n r)
    (hul : c ≤ q xu yl n r) (huu : c ≤ q xu yu n r) : c ≤ q x y n r := by
  obtain ⟨a, a₀, a₁, ha⟩ := interval_parameter hxl hxu
  obtain ⟨b, b₀, b₁, hb⟩ := interval_parameter hyl hyu
  rw [ha,hb]
  exact corner_lower_bound xl xu yl yu a b n r c a₀ a₁ b₀ b₁ hll hlu hul huu

theorem bernstein_on_closed_interval {A B C l u r c : F}
    (hl : l ≤ r) (hu : r ≤ u)
    (h0 : c ≤ polar A B C l l) (h1 : c ≤ polar A B C l u)
    (h2 : c ≤ polar A B C u u) : c ≤ polar A B C r r := by
  obtain ⟨z, z₀, z₁, hz⟩ := interval_parameter hl hu
  rw [hz]
  exact bernstein_lower_bound A B C l u z c z₀ z₁ h0 h1 h2

#print axioms interval_parameter
#print axioms rectangle_contains_no_lower_value
#print axioms bernstein_on_closed_interval
end XILONAI.SplitAlgebra
