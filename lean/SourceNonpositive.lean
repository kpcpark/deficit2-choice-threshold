import SourceReduction

namespace XilonOverlap
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem P_le_inv_one_add_sum (I : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ I, 0≤x i ∧ x i≤1) :
    XilonLocal.P I x ≤ 1/(1+∑ i ∈ I,x i) := by
  have H (J : Finset ι) (hj : ∀ i ∈ J, 0≤x i ∧ x i≤1) :
      XilonLocal.P J x*(1+∑ i ∈ J,x i) ≤ 1 := by
    induction J using Finset.induction_on with
    | empty => simp [XilonLocal.P]
    | @insert i J hi ih =>
      have h := hj i (mem_insert_self _ _)
      have hJ j hj' := hj j (mem_insert_of_mem hj')
      rw [XilonLocal.P,prod_insert hi,sum_insert hi,←XilonLocal.P]
      have h₀ : 0 ≤ XilonLocal.P J x := Finset.prod_nonneg (fun j hj' => sub_nonneg.mpr (hJ j hj').2)
      have hsum : 0 ≤ ∑ j ∈ J,x j := sum_nonneg (fun j hj' => (hJ j hj').1)
      have hh : (1-x i)*(1+(x i+∑ j ∈ J,x j)) ≤ 1+∑ j ∈ J,x j := by
        nlinarith only [sq_nonneg (x i),mul_nonneg h.1 hsum]
      calc
        _ = XilonLocal.P J x * ((1-x i)*(1+(x i+∑ j ∈ J,x j))) := by ring
        _ ≤ XilonLocal.P J x*(1+∑ j ∈ J,x j) := mul_le_mul_of_nonneg_left hh h₀
        _ ≤ 1 := ih hJ
  exact (le_div_iff₀ (by linarith only [sum_nonneg (fun i hi => (hx i hi).1)])).2 (H I hx)

private theorem c_lower (a b μ : ℝ) (hμ : 0≤μ) :
    sourceC a b ≤ C a b μ := by
  by_cases hab : a+b≤1
  · rw [sourceC,max_eq_left (sub_nonneg.mpr hab)]
    unfold C
    nlinarith only [sq_nonneg (μ-(1-(a+b))/2)]
  · rw [sourceC,max_eq_right (by linarith : 1-(a+b)≤0)]
    unfold C
    nlinarith only [sq_nonneg μ,mul_nonneg hμ (show 0≤a+b-1 by linarith)]

private theorem scalar_nonpositive (a b : ℝ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hc : sourceC a b≤0) : a/(1+a)+b/(1+b)-sourceC a b≤1/2 := by
  let u := a+b
  let v := a*b
  have hu₀ : 0≤u := add_nonneg ha.1 hb.1
  have hv : 0≤v := mul_nonneg ha.1 hb.1
  have hu : u≤1 := by
    by_contra! h
    have hc' : a*b≤0 := by
      rwa [sourceC,max_eq_right (by dsimp [u] at h; linarith : 1-(a+b)≤0),
        zero_pow (by decide : 2≠0),zero_div,sub_zero] at hc
    have ha' : 0<a := by dsimp [u] at h; linarith only [h,hb.2]
    have hb' : 0<b := by dsimp [u] at h; linarith only [h,ha.2]
    exact (not_lt_of_ge hc') (mul_pos ha' hb')
  have hc' : sourceC a b=v-(1-u)^2/4 := by
    unfold sourceC u v
    rw [max_eq_left (sub_nonneg.mpr hu)]
  have hv₁ : v≤(1-u)^2/4 := by linarith only [hc,hc']
  have hu₁ : 0<1+u := by linarith only [hu₀]
  have H : a/(1+a)+b/(1+b) = (u+2*v)/(1+u+v) := by
    dsimp [u,v]
    field_simp [show 1+a≠0 by linarith only [ha.1],show 1+b≠0 by linarith only [hb.1],
      show 1+(a+b)+a*b≠0 by dsimp [v] at hv; linarith only [hv,ha.1,hb.1]]
    ring
  rw [H,hc']
  calc
    _ ≤ (u+2*v)/(1+u)-(v-(1-u)^2/4) := by
      have hh := div_le_div_of_nonneg_left (show 0≤u+2*v by positivity) hu₁
        (show 1+u≤1+u+v by linarith)
      linarith only [hh]
    _ = u/(1+u)+((1-u)/(1+u))*v+(1-u)^2/4 := by field_simp; ring
    _ ≤ u/(1+u)+((1-u)/(1+u))*((1-u)^2/4)+(1-u)^2/4 := by
      have hh := mul_le_mul_of_nonneg_left hv₁ (div_nonneg (sub_nonneg.mpr hu) hu₁.le)
      linarith only [hh]
    _ = (1+u^2)/(2*(1+u)) := by field_simp; ring
    _ ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [mul_nonneg hu₀ (sub_nonneg.mpr hu)]

theorem source_nonpositive_lower (I : Finset ι) (x y g : ι → ℝ) (a b μ : ℝ)
    (ha : a=∑ i ∈ I,x i) (hb : b=∑ i ∈ I,y i)
    (ha' : 0≤a ∧ a≤1) (hb' : 0≤b ∧ b≤1) (hμ : 0≤μ)
    (hx : ∀ i ∈ I, 0≤x i ∧ x i≤1) (hy : ∀ i ∈ I, 0≤y i ∧ y i≤1)
    (hr : ∀ i ∈ I, 0≤rho x y g i ∧ rho x y g i≤1)
    (hp : ∀ i ∈ I, 0≤pair x y g i) (hc : sourceC a b≤0) :
    1/2 ≤ weight I x y g a b μ := by
  have hP₀ : 0≤P0 I x y g := P0_nonneg I x y g fun i hi => (hr i hi).1
  have hP₁ : P0 I x y g≤1 := by
    unfold P0
    simpa using (prod_le_prod (s:=I) (f:=rho x y g) (g:=fun _ => (1:ℝ))
      (fun i hi => (hr i hi).1) (fun i hi => (hr i hi).2))
  have hE := E_nonneg I x y g (fun i hi => (hr i hi).1) hp
  have hC := mul_le_mul_of_nonneg_right (c_lower a b μ hμ) hP₀
  have hC' := mul_le_mul_of_nonpos_left hP₁ hc
  rw [mul_one] at hC'
  have hX := P_le_inv_one_add_sum I x hx
  have hY := P_le_inv_one_add_sum I y hy
  rw [←ha] at hX
  rw [←hb] at hY
  have hX' := mul_le_mul_of_nonneg_left hX ha'.1
  have hY' := mul_le_mul_of_nonneg_left hY hb'.1
  rw [mul_one_div] at hX' hY'
  have H := scalar_nonpositive a b ha' hb' hc
  unfold weight tail
  linarith only [hE,hC,hC',hX',hY',H]

#print axioms source_nonpositive_lower
end XilonOverlap
