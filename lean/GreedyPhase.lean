import Orientation
import ActualRun
import BandCertificate
import Threshold

namespace XilonIntegrated
open Finset
open scoped BigOperators
open XilonGrid XilonLocal
open XilonExp (D)

variable {ι : Type*} [DecidableEq ι]

/-- Hypotheses at entry to the post-threshold, zero-common-incidence phase.
    The existence of such a run for a given list family is a separate issue. -/
structure Phase (R : XilonGreedy.Run ι) where
  x : ι → ℝ
  y : ι → ℝ
  a : ℝ
  b : ℝ
  hx : ∀ i, 0 ≤ x i
  hy : ∀ i, 0 ≤ y i
  hxy : ∀ i, x i+y i = R.mass i
  ha₀ : (16 : ℝ)/25 ≤ a
  hb₀ : (16 : ℝ)/25 ≤ b
  ha₁ : a ≤ 1
  hb₁ : b ≤ 1
  hxs : (∑ i ∈ R.active 0, x i) = a
  hys : (∑ i ∈ R.active 0, y i) = b
  hxl : ∀ t, x (R.left t) = x (R.pick t)/2
  hxr : ∀ t, x (R.right t) = x (R.pick t)/2
  hyl : ∀ t, y (R.left t) = y (R.pick t)/2
  hyr : ∀ t, y (R.right t) = y (R.pick t)/2
  hpeak : R.peak 0 ≤ 3/4

namespace Phase

variable {R : XilonGreedy.Run ι} (S : Phase R)

noncomputable def weight (t : ℕ) := weightAt R S.x S.y S.a S.b t

theorem xsum (t : ℕ) : (∑ i ∈ R.active t, S.x i) = S.a :=
  (R.component_conserved S.x S.hxl S.hxr t).trans S.hxs

theorem ysum (t : ℕ) : (∑ i ∈ R.active t, S.y i) = S.b :=
  (R.component_conserved S.y S.hyl S.hyr t).trans S.hys

include S in
theorem peak_cap (t : ℕ) : R.peak t ≤ 3/4 :=
  (R.peak_antitone (Nat.zero_le t)).trans S.hpeak

theorem split_gain (t : ℕ) (l u : ℚ) (v : ℤ)
    (hl₀ : (0:ℝ) ≤ (l:ℝ)) (hl : (l:ℝ) ≤ R.peak t)
    (hu : R.peak t ≤ (u:ℝ)) (hu₁ : (u:ℝ) < 1)
    (hc : intervalChecks l u v) :
    (R.peak t)^2*((v:ℝ)/(4*(D:ℝ))) ≤ S.weight t-S.weight (t+1) :=
  unordered_interval_sound R S.x S.y S.a S.b t v hl₀ hl hu hu₁
    S.ha₀ S.ha₁ S.hb₀ S.hb₁ S.hx S.hy S.hxy (S.xsum t) (S.ysum t)
    (S.hxl t) (S.hxr t) (S.hyl t) (S.hyr t) hc

/-- Monotonicity now follows from the actual checked coefficient, without
    a light-block assumption or an externally supplied step inequality. -/
theorem nonincrease_of_check (hglobal : intervalChecks 0 (3/4) 203695) (t : ℕ) : S.weight (t+1) ≤ S.weight t := by
  have H := S.split_gain t 0 (3/4) 203695 (by norm_num)
    (by simpa using R.peak_nonneg t)
    (by simpa using S.peak_cap t) (by norm_num) hglobal
  have hp : (0:ℝ) ≤ (R.peak t)^2*((203695:ℝ)/(4*(D:ℝ))) := by
    norm_num [D]
    positivity
  linarith only [H,hp]

private theorem point_range (b : Band) (k : ℕ) (hk : k ≤ 32) :
    0 ≤ point b k ∧ point b k ≤ 3/4 := by
  have hlo := (lo_ok b).1.le
  have hhi := (lo_ok b).2.le
  have hd : 0 ≤ 3/4-lo b := sub_nonneg.mpr hhi
  have hk' : (k : ℚ) ≤ 32 := by exact_mod_cast hk
  unfold point
  constructor
  · positivity
  · have hh := mul_le_mul_of_nonneg_left hk' hd
    linarith only [hh]

theorem checked_band_gain (b : Band) (hc : VerifiedBand b)
    (i : Fin 32) (j : Fin 9) (t : ℕ)
    (hl : (point b i.val : ℝ)/(2:ℝ)^j.val ≤ R.peak t)
    (hu : R.peak t ≤ (point b (i.val+1) : ℝ)/(2:ℝ)^j.val) :
    (R.peak t)^2*(coeff b i j : ℝ) ≤ S.weight t-S.weight (t+1) := by
  let l := point b i.val/(2:ℚ)^j.val
  let u := point b (i.val+1)/(2:ℚ)^j.val
  have hln : 0 ≤ l := div_nonneg (point_range b _ i.isLt.le).1 (by positivity)
  have hp : point b (i.val+1) ≤ 3/4 := (point_range b _ i.isLt).2
  have hd : (1:ℚ) ≤ (2:ℚ)^j.val := one_le_pow₀ (by norm_num)
  have hdu : u ≤ 3/4 := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℚ)^j.val)).2
    exact hp.trans (by linarith only [hd])
  have hu' : (u : ℝ) ≤ ((3/4 : ℚ) : ℝ) := by exact_mod_cast hdu
  have hureal : (u : ℝ) ≤ 3/4 := by norm_num at hu' ⊢; exact hu'
  have H := S.split_gain t l u (term b i j) (by exact_mod_cast hln)
    (by simpa [l] using hl) (by simpa [u] using hu) (by linarith)
    (hc i j)
  norm_num [coeff,D] at H ⊢
  exact H

/-- End of the post-threshold proof for every certified band. The general
    lemma takes the finite certificate as a proposition, so its proof does not
    depend on how that certificate is checked. -/
theorem excludes_of_checked_band (hF : R.Fresh)
    (hglobal : intervalChecks 0 (3/4) 203695) {start : ℕ}
    (b : Band) (hc : VerifiedBand b) (roots : Fin (groups b) ↪ ι)
    (hi : ∀ k, roots k ∈ R.active start)
    (m : ℝ) (hm₀ : (lo b : ℝ) ≤ m) (hm₁ : m ≤ 3/4)
    (hmass : ∀ k, R.mass (roots k) = m)
    (F : ℝ) (hthreshold : F-(1-Real.exp (-1))^2 ≤ (target b : ℝ)) :
    F < S.weight 0 := by
  obtain ⟨i,hl,hr⟩ := grid_covers b m hm₀ hm₁
  have hlo : (0:ℝ) < (lo b : ℝ) := by exact_mod_cast (lo_ok b).1
  have hL : 0 ≤ (point b i.val : ℝ) := by exact_mod_cast (point_range b _ i.isLt.le).1
  have hp k : 0 < R.mass (roots k) := by rw [hmass]; exact hlo.trans_le hm₀
  refine actual_no_candidate R hF roots hi hp hL (fun k => by rw [hmass]; exact hl)
    (fun j => (coeff b i j : ℝ)) (fun j => by
      have hh : 0 ≤ coeff b i j := by unfold coeff; positivity
      exact_mod_cast hh)
    S.x S.y S.a S.b F S.hx S.hy S.hxy S.xsum S.ysum S.peak_cap (S.nonincrease_of_check hglobal) ?_
    (hthreshold.trans_lt (gain_real b i))
  intro k j p
  dsimp only
  apply S.checked_band_gain b hc i j
  · rw [R.time_mass (hi k) (hp k),List.length_ofFn,hmass]
    exact div_le_div_of_nonneg_right hl (by positivity)
  · rw [R.time_mass (hi k) (hp k),List.length_ofFn,hmass]
    exact div_le_div_of_nonneg_right hr (by positivity)

/-- Instantiation with the seven finite executable certificates. -/
theorem excludes_band (hF : R.Fresh) {start : ℕ}
    (b : Band) (roots : Fin (groups b) ↪ ι)
    (hi : ∀ k, roots k ∈ R.active start)
    (m : ℝ) (hm₀ : (lo b : ℝ) ≤ m) (hm₁ : m ≤ 3/4)
    (hmass : ∀ k, R.mass (roots k) = m)
    (F : ℝ) (hthreshold : F-(1-Real.exp (-1))^2 ≤ (target b : ℝ)) :
    F < S.weight 0 :=
  S.excludes_of_checked_band hF global_check b (verified_band b) roots hi m hm₀ hm₁ hmass F hthreshold

theorem excludes_canonical_finite (hF : R.Fresh) {start : ℕ}
    (s : Fin 5) (roots : Fin (groups (finiteBand s)) ↪ ι)
    (hi : ∀ k, roots k ∈ R.active start)
    (m : ℝ) (hm₀ : (lo (finiteBand s) : ℝ) ≤ m) (hm₁ : m ≤ 3/4)
    (hmass : ∀ k, R.mass (roots k) = m) :
    (normalizedCanonical (18+s.val) : ℝ) < S.weight 0 :=
  S.excludes_band hF (finiteBand s) roots hi m hm₀ hm₁ hmass _ (finite_gap s).le

theorem excludes_children_finite (hF : R.Fresh) {start : ℕ}
    (s : Fin 5) (roots : Fin (groups .children) ↪ ι)
    (hi : ∀ k, roots k ∈ R.active start)
    (m : ℝ) (hm₀ : (lo .children : ℝ) ≤ m) (hm₁ : m ≤ 3/4)
    (hmass : ∀ k, R.mass (roots k) = m) :
    (normalizedCanonical (18+s.val) : ℝ) < S.weight 0 := by
  have ht : (target (finiteBand s):ℝ) ≤ (target .children:ℝ) := by
    exact_mod_cast children_uniform (finiteBand s)
  exact S.excludes_band hF .children roots hi m hm₀ hm₁ hmass _
    ((finite_gap s).le.trans ht)

theorem excludes_large_of_envelope (hF : R.Fresh) {start : ℕ}
    (b : Band) (hb : b = .children ∨ b = .s23plus)
    (roots : Fin (groups b) ↪ ι) (hi : ∀ k, roots k ∈ R.active start)
    (m : ℝ) (hm₀ : (lo b : ℝ) ≤ m) (hm₁ : m ≤ 3/4)
    (hmass : ∀ k, R.mass (roots k) = m)
    (F : ℝ) (hR : F-(1-Real.exp (-1))^2 ≤ (XILONAI.Energy.restReq : ℝ)) :
    F < S.weight 0 := by
  have hh : (target .s23plus:ℝ) ≤ (target b:ℝ) := by
    rcases hb with rfl | rfl
    · exact_mod_cast children_uniform .s23plus
    · exact le_rfl
  exact S.excludes_band hF b roots hi m hm₀ hm₁ hmass F
    (hR.trans (larger_reduction.le.trans hh))

#print axioms split_gain
#print axioms nonincrease_of_check
#print axioms checked_band_gain
#print axioms excludes_of_checked_band
#print axioms excludes_band
#print axioms excludes_canonical_finite
#print axioms excludes_children_finite
#print axioms excludes_large_of_envelope
end Phase
end XilonIntegrated
