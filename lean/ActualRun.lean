import LocalBridge
import Accounting

namespace XilonLocal
open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Accounting for the actual reduced weight, with the finite-stage double
    occupancy term. The supplied step gains can come from corner_to_actual_loss. -/
theorem actual_no_candidate (R : XilonGreedy.Run ι) (hF : R.Fresh) {start n k : ℕ}
    (roots : Fin k ↪ ι) (hi : ∀ i, roots i ∈ R.active start)
    (hp : ∀ i, 0 < R.mass (roots i))
    {L : ℝ} (hL : 0 ≤ L) (hLm : ∀ i, L ≤ R.mass (roots i))
    (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (x y : ι → ℝ) (a b F : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : ∀ t, (∑ i ∈ R.active t, x i) = a)
    (hys : ∀ t, (∑ i ∈ R.active t, y i) = b)
    (hpeak : ∀ t, R.peak t ≤ 3/4)
    (hmono : ∀ t, weightAt R x y a b (t+1) ≤ weightAt R x y a b t)
    (hstep : ∀ (i : Fin k) (j : Fin n) (p : Fin j.val → Bool),
      let t := R.time (roots i) start (List.ofFn p)
      (R.peak t)^2*c j ≤ weightAt R x y a b t-weightAt R x y a b (t+1))
    (hcert : F-(1-Real.exp (-1))^2 < (k : ℝ)*(L^2*(∑ j : Fin n, c j/(2:ℝ)^j.val))) :
    F < weightAt R x y a b 0 :=
  XilonGreedy.Run.exceeds_threshold a b _ F _
    (R.simultaneous_loss hF roots hi hp hL hLm c hc _ hmono hstep _
      (actual_weight_limit R x y a b hx hy hxy hxs hys hpeak))
    hcert

#print axioms actual_no_candidate
end XilonLocal
