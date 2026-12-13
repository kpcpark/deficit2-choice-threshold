import Descendants
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators

namespace XilonGreedy.Run
open Finset Filter
open scoped BigOperators Topology

variable {ι : Type*} [DecidableEq ι] (R : Run ι)

theorem loss_telescope (W : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range N, (W k-W (k+1))) = W 0-W N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih]; ring

/-- A finite family of distinct steps can be charged against the total loss. -/
theorem finite_loss {β : Type*} (I : Finset β) (τ : β → ℕ)
    (hinj : Set.InjOn τ ↑I) (W : ℕ → ℝ) (v : β → ℝ)
    (hmono : ∀ t, W (t+1) ≤ W t)
    (hcharge : ∀ i ∈ I, v i ≤ W (τ i)-W (τ i+1))
    (lim : ℝ) (hlim : Tendsto W atTop (𝓝 lim)) :
    (∑ i ∈ I, v i) ≤ W 0-lim := by
  classical
  have he : ∀ᶠ N in atTop, (∑ i ∈ I, v i) ≤ W 0-W N := by
    refine eventually_atTop.2 ⟨(I.image τ).sup id + 1, fun N hN => ?_⟩
    have hsub : I.image τ ⊆ range N := by
      intro t ht
      apply mem_range.mpr
      have hh : t ≤ (I.image τ).sup id := Finset.le_sup (f := id) ht
      omega
    calc
      _ ≤ ∑ i ∈ I, (W (τ i)-W (τ i+1)) := sum_le_sum hcharge
      _ = ∑ t ∈ I.image τ, (W t-W (t+1)) := (sum_image (f := fun t => W t-W (t+1)) hinj).symm
      _ ≤ ∑ t ∈ range N, (W t-W (t+1)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => sub_nonneg.mpr (hmono t))
      _ = _ := loss_telescope W N
  exact ge_of_tendsto (tendsto_const_nhds.sub hlim) he

/-- All nodes in the first n levels of one tracked binary family are charged
    without double counting. The coefficient is c(L/2^j,U/2^j), supplied by
    the one-step bounds. -/
theorem family_loss (hF : R.Fresh) {root : ι} {start n : ℕ}
    (hi : root ∈ R.active start) (hp : 0 < R.mass root)
    {L : ℝ} (hL : 0 ≤ L) (hLm : L ≤ R.mass root)
    (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (W : ℕ → ℝ) (hmono : ∀ t, W (t+1) ≤ W t)
    (hstep : ∀ (j : Fin n) (p : Fin j.val → Bool),
      let t := R.time root start (List.ofFn p)
      (R.peak t)^2*c j ≤ W t-W (t+1))
    (lim : ℝ) (hlim : Tendsto W atTop (𝓝 lim)) :
    L^2*(∑ j : Fin n, c j/(2:ℝ)^j.val) ≤ W 0-lim := by
  classical
  let Address := Σ j : Fin n, Fin j.val → Bool
  let τ (a : Address) := R.time root start (List.ofFn a.2)
  let v (a : Address) := (L/(2:ℝ)^a.1.val)^2*c a.1
  have hτ : Function.Injective τ := by
    intro a b hab
    obtain ⟨j,p⟩ := a
    obtain ⟨k,q⟩ := b
    have hh := R.time_injective hF hi hp hab
    have he : j=k := Fin.ext (by simpa using congrArg List.length hh)
    subst k
    exact congrArg (Sigma.mk j) (List.ofFn_injective hh)
  have he (a : Address) (_ : a ∈ (univ : Finset Address)) :
      v a ≤ W (τ a)-W (τ a+1) := by
    have ht : R.peak (τ a) = R.mass root/(2:ℝ)^a.1.val := by
      simpa [τ] using R.time_mass hi hp (List.ofFn a.2)
    have hle : L/(2:ℝ)^a.1.val ≤ R.peak (τ a) := by
      rw [ht]
      exact div_le_div_of_nonneg_right hLm (by positivity)
    have hsq := pow_le_pow_left₀ (div_nonneg hL (by positivity : 0 ≤ (2:ℝ)^a.1.val)) hle 2
    exact (mul_le_mul_of_nonneg_right hsq (hc a.1)).trans (hstep a.1 a.2)
  have hl := finite_loss (univ : Finset Address) τ hτ.injOn W v hmono he lim hlim
  have hs : (∑ a : Address, v a) = L^2*(∑ j : Fin n, c j/(2:ℝ)^j.val) := by
    rw [Fintype.sum_sigma, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [v, sum_const, card_univ, Fintype.card_pi_const, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hn : (0:ℝ) < (2:ℝ)^j.val := by positivity
    field_simp [hn.ne']
  exact hs ▸ hl

/-- The accounting bound for any finite number of distinct tracked roots.
    Taking k=2 gives the factor two in the post-threshold proof. -/
theorem simultaneous_loss (hF : R.Fresh) {start n k : ℕ}
    (roots : Fin k ↪ ι)
    (hi : ∀ i, roots i ∈ R.active start)
    (hp : ∀ i, 0 < R.mass (roots i))
    {L : ℝ} (hL : 0 ≤ L) (hLm : ∀ i, L ≤ R.mass (roots i))
    (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (W : ℕ → ℝ) (hmono : ∀ t, W (t+1) ≤ W t)
    (hstep : ∀ (i : Fin k) (j : Fin n) (p : Fin j.val → Bool),
      let t := R.time (roots i) start (List.ofFn p)
      (R.peak t)^2*c j ≤ W t-W (t+1))
    (lim : ℝ) (hlim : Tendsto W atTop (𝓝 lim)) :
    (k : ℝ)*(L^2*(∑ j : Fin n, c j/(2:ℝ)^j.val)) ≤ W 0-lim := by
  classical
  let Address := Σ j : Fin n, Fin j.val → Bool
  let τ (a : Fin k × Address) := R.time (roots a.1) start (List.ofFn a.2.2)
  let v (a : Fin k × Address) := (L/(2:ℝ)^a.2.1.val)^2*c a.2.1
  have hτ : Function.Injective τ := by
    rintro ⟨i,j,p⟩ ⟨i',j',p'⟩ hh
    have hei : i=i' := by
      by_contra hn
      exact R.time_disjoint hF (hi i) (hi i') (hp i) (hp i')
        (fun h => hn (roots.injective h)) _ _ hh
    subst i'
    have hpp := R.time_injective hF (hi i) (hp i) hh
    have hjj : j=j' := Fin.ext (by simpa using congrArg List.length hpp)
    subst j'
    have hpp' : p = p' := List.ofFn_injective hpp
    subst p'
    rfl
  have hw (a : Fin k × Address) (_ : a ∈ (univ : Finset (Fin k × Address))) :
      v a ≤ W (τ a)-W (τ a+1) := by
    have ht : R.peak (τ a) = R.mass (roots a.1)/(2:ℝ)^a.2.1.val := by
      simpa [τ] using R.time_mass (hi a.1) (hp a.1) (List.ofFn a.2.2)
    have hle : L/(2:ℝ)^a.2.1.val ≤ R.peak (τ a) := by
      rw [ht]
      exact div_le_div_of_nonneg_right (hLm a.1) (by positivity)
    have hsq := pow_le_pow_left₀ (div_nonneg hL (by positivity : 0 ≤ (2:ℝ)^a.2.1.val)) hle 2
    exact (mul_le_mul_of_nonneg_right hsq (hc a.2.1)).trans (hstep a.1 a.2.1 a.2.2)
  have hl := finite_loss (univ : Finset (Fin k × Address)) τ hτ.injOn W v hmono hw lim hlim
  have hs : (∑ a : Fin k × Address, v a) = (k : ℝ)*(L^2*(∑ j : Fin n, c j/(2:ℝ)^j.val)) := by
    rw [Fintype.sum_prod_type]
    have ha (i : Fin k) : (∑ a : Address, v (i,a)) = L^2*(∑ j : Fin n, c j/(2:ℝ)^j.val) := by
      rw [Fintype.sum_sigma, mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [v, sum_const, card_univ, Fintype.card_pi_const, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hn : (0:ℝ) < (2:ℝ)^j.val := by positivity
      field_simp [hn.ne']
    simp_rw [ha, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hs ▸ hl

#print axioms finite_loss
#print axioms family_loss
#print axioms simultaneous_loss
end XilonGreedy.Run
