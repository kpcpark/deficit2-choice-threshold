import Limit
import Accounting

namespace XilonGreedy.Run
open Finset Filter
open scoped BigOperators Topology

variable {ι : Type*} [DecidableEq ι] (R : Run ι)
noncomputable def reducedWeight (x y : ι → ℝ) (a b : ℝ) (t : ℕ) : ℝ :=
  1-a*(∏ i ∈ R.active t, (1-x i))-b*(∏ i ∈ R.active t, (1-y i))
    +a*b*(∏ i ∈ R.active t, (1-(x i+y i)))

/-- Conditional contradiction for the greedy phase: the hypotheses expose
    exactly where the per-step inequalities and finite certificate must plug in. -/
theorem no_candidate_of_gain (hF : R.Fresh) {start n k : ℕ}
    (roots : Fin k ↪ ι) (hi : ∀ i, roots i ∈ R.active start)
    (hp : ∀ i, 0 < R.mass (roots i))
    {L : ℝ} (hL : 0 ≤ L) (hLm : ∀ i, L ≤ R.mass (roots i))
    (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (x y : ι → ℝ) (a b F : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : ∀ t, (∑ i ∈ R.active t, x i) = a)
    (hys : ∀ t, (∑ i ∈ R.active t, y i) = b)
    (hmono : ∀ t, R.reducedWeight x y a b (t+1) ≤ R.reducedWeight x y a b t)
    (hstep : ∀ (i : Fin k) (j : Fin n) (p : Fin j.val → Bool),
      let t := R.time (roots i) start (List.ofFn p)
      (R.peak t)^2*c j ≤ R.reducedWeight x y a b t-R.reducedWeight x y a b (t+1))
    (hcert : F-(1-Real.exp (-1))^2 < (k : ℝ)*(L^2*(∑ j : Fin n, c j/(2:ℝ)^j.val))) :
    F < R.reducedWeight x y a b 0 := by
  have H := R.weight_limit x y a b (fun _ => 0) hx hy hxy hxs hys tendsto_const_nhds
  have hlim : Tendsto (R.reducedWeight x y a b) atTop
      (𝓝 ((1-a*Real.exp (-a))*(1-b*Real.exp (-b)))) := by
    convert H using 1
    funext t
    simp [reducedWeight]
  exact exceeds_threshold a b _ F _
    (R.simultaneous_loss hF roots hi hp hL hLm c hc _ hmono hstep _ hlim) hcert

#print axioms no_candidate_of_gain
end XilonGreedy.Run
