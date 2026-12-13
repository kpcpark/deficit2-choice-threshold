import DeficitGap
import DeficitFinite
namespace XILONAI.DeficitOne
open Finset BipartiteChoice XilonGrid
set_option autoImplicit false

theorem two_star_strict (s a b : ℕ) (hs : 6≤s) (ha : 1≤a) (hb : 1≤b) (hab : a+b≤s) :
    (normalizedCanonical s:ℝ) < sigma a * sigma b := by
  by_cases H : s<23
  · have R := (Rat.cast_lt (K:=ℝ)).2
      (finite_two_star_table ⟨s,H⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ hs ha hb hab)
    push_cast [sigmaQ] at R
    exact R
  let y := Real.exp (-1)
  let A : ℝ := 2*a+3
  let B : ℝ := 2*b+3
  have p := pConst_pos
  have y0 : 0<y := Real.exp_pos _
  have A0 : 0<A := by dsimp [A]; positivity
  have B0 : 0<B := by dsimp [B]; positivity
  have hplus : A+B≤2*((s:ℝ)+3) := by
    have H := (show (a:ℝ)+b≤s by exact_mod_cast hab)
    dsimp [A,B]; linarith
  have gap := canonical_gap_over_s s (by omega)
  have harmonic : 2/((s:ℝ)+3)≤A⁻¹+B⁻¹ := by
    calc
      _ = 4/(2*((s:ℝ)+3)) := by field_simp; ring
      _ ≤ 4/(A+B) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hplus
      _ ≤ _ := by
        field_simp [A0.ne',B0.ne',(add_pos A0 B0).ne']
        nlinarith [sq_nonneg (A-B)]
  have HP : (93:ℝ)/400 ≤ pConst*y := by
    have H := XilonExp.inverse_e_product
    simpa [pConst,y,mul_comm] using H.le
  have K : (13/40:ℝ)/s < ((93:ℝ)/400)*(2/((s:ℝ)+3)) := by
    have hs0 : 0<(s:ℝ) := by positivity
    have hsR : (23:ℝ)≤s := by exact_mod_cast (show 23≤s by omega)
    field_simp [hs0.ne',show (s:ℝ)+3≠0 by positivity]
    linarith
  have L := mul_le_mul HP harmonic (by positivity : 0≤2/((s:ℝ)+3))
    (mul_nonneg p.le y0.le)
  have sa : pConst+y/A ≤ sigma a := sigma_finite_correction a ha
  have sb : pConst+y/B ≤ sigma b := sigma_finite_correction b hb
  have M := mul_le_mul sa sb (by positivity : 0≤pConst+y/B)
    ((by positivity : 0≤pConst+y/A).trans sa)
  have NN : 0≤(y/A)*(y/B) := by positivity
  have E : (pConst+y/A)*(pConst+y/B)=pConst^2+pConst*y*(A⁻¹+B⁻¹)+(y/A)*(y/B) := by
    simp only [div_eq_mul_inv]
    ring
  rw [E] at M
  linarith only [gap,K,L,M,NN]

#print axioms two_star_strict
end XILONAI.DeficitOne
