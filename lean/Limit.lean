import Greedy
import LogBridge

namespace XilonGreedy.Run
open Finset Filter
open scoped BigOperators Topology

variable {ι : Type*} [DecidableEq ι] (R : Run ι)

/-- Any component that is halved in each child has constant total mass. -/
theorem component_conserved (w : ι → ℝ)
    (hl : ∀ t, w (R.left t) = w (R.pick t)/2)
    (hr : ∀ t, w (R.right t) = w (R.pick t)/2) :
    ∀ t, (∑ i ∈ R.active t, w i) = ∑ i ∈ R.active 0, w i := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    let s := (R.active t).erase (R.pick t)
    have hnr : R.right t ∉ s := fun h => R.freshRight t (mem_of_mem_erase h)
    have hnl : R.left t ∉ insert (R.right t) s := by
      simp only [mem_insert,not_or]
      exact ⟨R.distinct t, fun h => R.freshLeft t (mem_of_mem_erase h)⟩
    have he : (∑ i ∈ s, w i) + w (R.pick t) = ∑ i ∈ R.active t, w i :=
      sum_erase_add _ _ (R.selected t)
    rw [R.step]
    change (∑ i ∈ insert (R.left t) (insert (R.right t) s), w i) = _
    rw [sum_insert hnl, sum_insert hnr, hl, hr]
    linarith only [he,ih]

theorem component_limit (w : ι → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ R.mass i)
    (hs : ∀ t, (∑ i ∈ R.active t, w i) = a) :
    Tendsto (fun t => ∏ i ∈ R.active t, (1-w i)) atTop (𝓝 (Real.exp (-a))) := by
  have hpeak := R.peak_limit
  have hc : ContinuousAt (fun z : ℝ => Real.exp (-(1+z/(2*(1-z)))*a)) 0 := by
    fun_prop (disch := norm_num)
  have hlo : Tendsto (fun t => Real.exp (-(1+R.peak t/(2*(1-R.peak t)))*a))
      atTop (𝓝 (Real.exp (-a))) := by
    simpa [Function.comp_def] using hc.tendsto.comp hpeak
  obtain ⟨T,hT⟩ := R.eventually_peak_lt (show (0:ℝ)<1 by norm_num)
  have bb : ∀ t ≥ T,
      Real.exp (-(1+R.peak t/(2*(1-R.peak t)))*a) ≤ (∏ i ∈ R.active t, (1-w i)) ∧
        (∏ i ∈ R.active t, (1-w i)) ≤ Real.exp (-a) := by
    intro t ht
    have b := XilonLog.product_bounds (R.active t) w 1 (R.peak t) (hT t ht)
      (fun i hi => ⟨(hw i).1, (hw i).2.trans (R.maximal t i hi)⟩)
    rw [hs] at b
    norm_num [XilonLog.majorant] at b ⊢
    exact b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (eventually_atTop.2 ⟨T, fun t ht => (bb t ht).1⟩)
    (eventually_atTop.2 ⟨T, fun t ht => (bb t ht).2⟩)

/-- The explicitly supplied error sequence must tend to zero; taking it
    identically zero gives the fully collision-free product. -/
theorem weight_limit (x y : ι → ℝ) (a b : ℝ) (err : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : ∀ t, (∑ i ∈ R.active t, x i) = a)
    (hys : ∀ t, (∑ i ∈ R.active t, y i) = b)
    (herr : Tendsto err atTop (𝓝 0)) :
    Tendsto (fun t =>
      1-a*(∏ i ∈ R.active t, (1-x i))-b*(∏ i ∈ R.active t, (1-y i))
        +a*b*(∏ i ∈ R.active t, (1-(x i+y i))) + err t) atTop
      (𝓝 ((1-a*Real.exp (-a))*(1-b*Real.exp (-b)))) := by
  have X := R.component_limit x a (fun i => ⟨hx i, by linarith only [hy i,hxy i]⟩) hxs
  have Y := R.component_limit y b (fun i => ⟨hy i, by linarith only [hx i,hxy i]⟩) hys
  have Z := R.component_limit (fun i => x i+y i) (a+b)
    (fun i => ⟨add_nonneg (hx i) (hy i),(hxy i).le⟩)
    (fun t => by rw [sum_add_distrib,hxs,hys])
  have H := (((tendsto_const_nhds (x := (1:ℝ))).sub (X.const_mul a)).sub
    (Y.const_mul b)).add (Z.const_mul (a*b)) |>.add herr
  convert H using 2
  rw [neg_add,Real.exp_add]
  ring

/-- The limiting weight is at least the benchmark used in the contradiction. -/
theorem limit_ge_benchmark (a b : ℝ) :
    (1-Real.exp (-1))^2 ≤ (1-a*Real.exp (-a))*(1-b*Real.exp (-b)) := by
  have hp : 0 ≤ 1-Real.exp (-1) := by
    have hh := Real.exp_le_exp_of_le (show (-1:ℝ) ≤ 0 by norm_num)
    simpa using sub_nonneg.mpr hh
  have ha := sub_le_sub_left (XilonLog.endpoint_upper a) (1:ℝ)
  have hb := sub_le_sub_left (XilonLog.endpoint_upper b) (1:ℝ)
  rw [sq]
  exact mul_le_mul ha hb hp (hp.trans ha)

theorem exceeds_threshold (a b initial F loss : ℝ)
    (hcharge : loss ≤ initial-(1-a*Real.exp (-a))*(1-b*Real.exp (-b)))
    (hcert : F-(1-Real.exp (-1))^2 < loss) : F < initial := by
  linarith only [hcharge,hcert,limit_ge_benchmark a b]

#print axioms component_conserved
#print axioms component_limit
#print axioms weight_limit
#print axioms exceeds_threshold
end XilonGreedy.Run
