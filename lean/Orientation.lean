import IntervalSound

namespace XilonLocal
open Finset
open XilonExp (D)

variable {ι : Type*} [DecidableEq ι]

theorem weight_swap (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b : ℝ) (t : ℕ) :
    weightAt R x y a b t = weightAt R y x b a t := by
  have hr : rho x y = rho y x := by
    funext i
    unfold rho
    ring
  have hP (s : Finset ι) : P0 s x y = P0 s y x := by unfold P0; rw [hr]
  have hE (s : Finset ι) : E s x y = E s y x := by
    unfold E
    apply sum_congr rfl
    intro i _
    rw [hP]
    ring
  unfold weightAt W
  rw [hP,hE]
  ring

private theorem smaller_ratio {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x+y=m) (h : x≤y) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1/2 ∧ x = m*r ∧ y = m*(1-r) := by
  by_cases hm : m=0
  · exact ⟨0, le_rfl, by norm_num, by linarith, by linarith⟩
  have hm' : 0 < m := lt_of_le_of_ne (by linarith) (Ne.symm hm)
  have he : m*(x/m) = x := by field_simp [hm]
  refine ⟨x/m, div_nonneg hx hm'.le, (div_le_iff₀ hm').2 (by linarith),
    he.symm, ?_⟩
  rw [mul_sub,mul_one,he]
  linarith

/-- The same certified bound is valid regardless of which centre gives the
    smaller selected incidence. -/
theorem unordered_interval_sound (R : XilonGreedy.Run ι) (x y : ι → ℝ)
    (a b : ℝ) (t : ℕ) {l u : ℚ} (v : ℤ)
    (hL : (0 : ℝ) ≤ (l : ℝ)) (hLm : (l : ℝ) ≤ R.peak t)
    (hmU : R.peak t ≤ (u : ℝ)) (hU : (u : ℝ) < 1)
    (ha₀ : (16 : ℝ)/25 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (16 : ℝ)/25 ≤ b) (hb₁ : b ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : (∑ i ∈ R.active t, x i) = a) (hys : (∑ i ∈ R.active t, y i) = b)
    (hxl : x (R.left t) = x (R.pick t)/2)
    (hxr : x (R.right t) = x (R.pick t)/2)
    (hyl : y (R.left t) = y (R.pick t)/2)
    (hyr : y (R.right t) = y (R.pick t)/2)
    (hchecks : intervalChecks l u v) :
    (R.peak t)^2*((v : ℝ)/(4*(D : ℝ))) ≤ weightAt R x y a b t-weightAt R x y a b (t+1) := by
  by_cases h : x (R.pick t) ≤ y (R.pick t)
  · obtain ⟨r,h₀,h₁,hα,hβ⟩ := smaller_ratio (hx _) (hy _) (hxy (R.pick t)) h
    exact interval_sound R x y a b t v hL hLm hmU hU h₀ h₁ ha₀ ha₁ hb₀ hb₁ hx hy hxy
      hxs hys hα hβ hxl hxr hyl hyr hchecks
  · have hxy' (i) : y i+x i = R.mass i := by rw [add_comm,hxy]
    obtain ⟨r,h₀,h₁,hβ,hα⟩ := smaller_ratio (hy _) (hx _) (hxy' (R.pick t)) (le_of_not_ge h)
    rw [weight_swap R x y a b t,weight_swap R x y a b (t+1)]
    exact interval_sound R y x b a t v hL hLm hmU hU h₀ h₁ hb₀ hb₁ ha₀ ha₁ hy hx hxy'
      hys hxs hβ hα hyl hyr hxl hxr hchecks

#print axioms weight_swap
#print axioms unordered_interval_sound
end XilonLocal
