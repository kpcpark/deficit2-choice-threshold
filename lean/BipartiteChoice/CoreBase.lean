import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import CoreDomain
import BipartiteChoice.Statement

/-!
# BipartiteChoice — Module 1a: Analytic & Covering Base (`BipartiteChoice/CoreBase.lean`)

First-principles Lean 4.36.0 base submodule of Module 1 (`BipartiteChoice/Core.lean` imports and
re-exports this module) for `arXiv:2612.00371v1` (Allagan et al., 30 Nov 2026):
1. Elementary exponential bounds (`e^{-t - t²} ≤ 1 - t` on `[0, 1/2]`), `(1 - c/n)^n → e^{-c}`,
   and `U_2(ℓ) / ℓ^ℓ → p²` without heavy calculus imports.
2. Polymorphic `[DecidableEq α]` minimal hitting set API (private-list characterization, `τ ≤ r`,
   invariance under reindexing and injective color relabeling).
3. Disjoint-union factorization (`minimalHittingSets_append`, `tau_append`, `deficit_append`,
   `hittingWeight_append`, `pairwise_disjoint_weight_one`).
4. `Theorem 2.2` (`thm:weighted`) by strong induction (zero probability/measure theory)
   and `Lemma 2.1` (`lem:criterion`) giving `t_k(ℓ) ≥ Γ_k · ℓ^ℓ`.
5. Erdős–Rubin–Taylor non-vacuity (`1 ≤ t_k(ℓ) ≤ ℓ^ℓ`), direct explicit completion
   `t_2(ℓ) ≤ U_2(ℓ)` (`ℓ ≥ 3`), and the squeeze-limit bridge for `ChoiceThresholdLimitK2Statement`.
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Elementary Exponential Bounds & Asymptotic Limit of `U_2(ℓ) / ℓ^ℓ` -/

section ExpAndLimit

open Filter Topology

lemma exp_neg_sub_sq_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-t - t ^ 2) ≤ 1 - t := by
  have hu : 0 ≤ t + t ^ 2 := by nlinarith
  have hsum := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hpoly : 1 ≤ (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by
    have : t ^ 2 ≤ 1 / 4 := by nlinarith
    have : t ^ 3 ≤ 1 / 8 := by nlinarith
    have : 0 ≤ t ^ 2 * (1 - t - t ^ 2 - t ^ 3) := by nlinarith
    nlinarith
  have hexp_pos : 0 < Real.exp (t + t ^ 2) := Real.exp_pos _
  have hmul : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  calc
    Real.exp (-t - t ^ 2) = Real.exp (-(t + t ^ 2)) := by ring_nf
    _ = 1 * (Real.exp (t + t ^ 2))⁻¹ := by rw [one_mul, Real.exp_neg]
    _ ≤ (1 - t) * Real.exp (t + t ^ 2) * (Real.exp (t + t ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hexp_pos.le)
    _ = 1 - t := by field_simp [hexp_pos.ne']

lemma pConst_pos : 0 < pConst := by
  unfold pConst
  have h : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_zero] at h
  linarith

lemma pConst_lt_one : pConst < 1 := by
  unfold pConst; linarith [Real.exp_pos (-1)]

lemma exp_neg_one_gt_five_sixteenths : (5 / 16 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  linarith [Real.exp_one_lt_d9]

lemma pConst_lt_eleven_sixteenths : pConst < 11 / 16 := by
  unfold pConst; linarith [exp_neg_one_gt_five_sixteenths]

lemma pConst_sq_lt_two_fifths : pConst ^ 2 < 2 / 5 := by
  have hinv_lo : (10000000000 / 27182818286 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hp_hi : pConst < 6322 / 10000 := by unfold pConst; linarith
  have hp_pos : 0 < pConst := pConst_pos
  nlinarith

lemma tendsto_one_sub_div_pow_exp (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (1 - c / (n : ℝ)) ^ n) atTop (nhds (Real.exp (-c))) := by
  have hlow : Tendsto (fun n : ℕ => Real.exp (-c - c ^ 2 / (n : ℝ))) atTop (nhds (Real.exp (-c))) := by
    have hdiv : Tendsto (fun n : ℕ => c ^ 2 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun n : ℕ => -c - c ^ 2 / (n : ℝ)) atTop (nhds (-c)) := by
      simpa using tendsto_const_nhds.sub hdiv
    exact (Real.continuous_exp.tendsto (-c)).comp hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (Nat.ceil (2 * c) + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2c : 2 * c ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil (2 * c)) (by exact_mod_cast (by omega : Nat.ceil (2 * c) ≤ n))
    have ht1 : c / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sub_sq_le_one_sub (by positivity) ht1) n
    have heq : (Real.exp (-(c / (n : ℝ)) - (c / (n : ℝ)) ^ 2)) ^ n =
        Real.exp (-c - c ^ 2 / (n : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
    linarith [heq ▸ hpow]
  · filter_upwards [eventually_ge_atTop (Nat.ceil c + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hc_le : c ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil c) (by exact_mod_cast (by omega : Nat.ceil c ≤ n))
    have h1 : 0 ≤ 1 - c / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_pos]; exact hc_le
    have hstep : 1 - c / (n : ℝ) ≤ Real.exp (-(c / (n : ℝ))) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(c / (n : ℝ)))
    have hpow := pow_le_pow_left₀ h1 hstep n
    have heq : (Real.exp (-(c / (n : ℝ)))) ^ n = Real.exp (-c) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
    linarith [heq ▸ hpow]

lemma two_mul_pred_pow_le (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : 2 * (ℓ - 1) ^ ℓ ≤ ℓ ^ ℓ := by
  have hℓpos : (0 : ℝ) < ℓ := by positivity
  have hcast : ((2 * (ℓ - 1) ^ ℓ : ℕ) : ℝ) ≤ ((ℓ ^ ℓ : ℕ) : ℝ) := by
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]; push_cast
    have hdiv : ((ℓ : ℝ) - 1) / (ℓ : ℝ) = 1 - 1 / (ℓ : ℝ) := by field_simp [hℓpos.ne']
    have h1 : 0 ≤ 1 - 1 / (ℓ : ℝ) := by
      rw [sub_nonneg, div_le_one hℓpos]; exact_mod_cast (by omega : 1 ≤ ℓ)
    have hstep : 1 - 1 / (ℓ : ℝ) ≤ Real.exp (-(1 / (ℓ : ℝ))) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (ℓ : ℝ)))
    have hle : (1 - 1 / (ℓ : ℝ)) ^ ℓ ≤ Real.exp (-1) := by
      calc (1 - 1 / (ℓ : ℝ)) ^ ℓ ≤ (Real.exp (-(1 / (ℓ : ℝ)))) ^ ℓ := pow_le_pow_left₀ h1 hstep ℓ
        _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hℓpos.ne']
    have hexp_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hpow_pos : (0 : ℝ) < (ℓ : ℝ) ^ ℓ := by positivity
    have hEq : ((ℓ : ℝ) - 1) ^ ℓ = (1 - 1 / (ℓ : ℝ)) ^ ℓ * (ℓ : ℝ) ^ ℓ := by
      rw [← mul_pow, ← hdiv, div_mul_cancel₀ _ hℓpos.ne']
    rw [hEq]; nlinarith
  exact_mod_cast hcast

lemma tendsto_U2_div_pow :
    Tendsto (fun ℓ : ℕ => (U2 ℓ : ℝ) / (ℓ : ℝ) ^ ℓ) atTop (nhds (pConst ^ 2)) := by
  have h1 := tendsto_one_sub_div_pow_exp 1 (by norm_num)
  have h2 := tendsto_one_sub_div_pow_exp 2 (by norm_num)
  have hrem : Tendsto (fun ℓ : ℕ => (1 / (ℓ : ℝ)) * (1 - 2 / (ℓ : ℝ)) ^ (ℓ - 2)) atTop (nhds 0) := by
    have hinv : Tendsto (fun ℓ : ℕ => (1 : ℝ) / (ℓ : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with ℓ hℓ
      have hℓpos : (0 : ℝ) < ℓ := by positivity
      have hge : 0 ≤ 1 - 2 / (ℓ : ℝ) := by
        rw [sub_nonneg, div_le_one hℓpos]; exact_mod_cast (by omega : 2 ≤ ℓ)
      positivity
    · filter_upwards [eventually_ge_atTop 3] with ℓ hℓ
      have hℓpos : (0 : ℝ) < ℓ := by positivity
      have hge : 0 ≤ 1 - 2 / (ℓ : ℝ) := by
        rw [sub_nonneg, div_le_one hℓpos]; exact_mod_cast (by omega : 2 ≤ ℓ)
      have hle1 : (1 - 2 / (ℓ : ℝ)) ^ (ℓ - 2) ≤ 1 :=
        pow_le_one₀ hge (by linarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hℓpos.le])
      nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hℓpos.le]
  have hcomb : Tendsto (fun ℓ : ℕ =>
      1 - 2 * (1 - 1 / (ℓ : ℝ)) ^ ℓ + (1 - 2 / (ℓ : ℝ)) ^ ℓ +
      (1 / (ℓ : ℝ)) * (1 - 2 / (ℓ : ℝ)) ^ (ℓ - 2)) atTop (nhds (pConst ^ 2)) := by
    have hlim : 1 - 2 * Real.exp (-1) + Real.exp (-2) + 0 = pConst ^ 2 := by
      unfold pConst
      have hsq : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      linarith
    rw [← hlim]
    exact (((tendsto_const_nhds.sub (h1.const_mul 2)).add h2).add hrem)
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with ℓ hℓ
  have hℓpos : (0 : ℝ) < ℓ := by positivity
  have hle_sub : 2 * (ℓ - 1) ^ ℓ ≤ ℓ ^ ℓ + (ℓ - 2) ^ ℓ :=
    le_trans (two_mul_pred_pow_le ℓ (by omega)) (Nat.le_add_right _ _)
  unfold U2 N2
  rw [Nat.cast_add, Nat.cast_sub hle_sub, Nat.cast_add]
  have hc1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1≤ℓ by omega))
  have hc2 : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by simpa only [Nat.cast_ofNat] using (Nat.cast_sub (R := ℝ) (show 2≤ℓ by omega))
  push_cast; rw [hc1, hc2]
  have hd1 : (1 - 1 / (ℓ : ℝ)) ^ ℓ = ((ℓ : ℝ) - 1) ^ ℓ / (ℓ : ℝ) ^ ℓ := by
    rw [← div_pow]; congr 1; field_simp [hℓpos.ne']
  have hd2 : (1 - 2 / (ℓ : ℝ)) ^ ℓ = ((ℓ : ℝ) - 2) ^ ℓ / (ℓ : ℝ) ^ ℓ := by
    rw [← div_pow]; congr 1; field_simp [hℓpos.ne']
  have hd3 : (1 / (ℓ : ℝ)) * (1 - 2 / (ℓ : ℝ)) ^ (ℓ - 2) =
      (ℓ : ℝ) * ((ℓ : ℝ) - 2) ^ (ℓ - 2) / (ℓ : ℝ) ^ ℓ := by
    have hpow_split : (ℓ : ℝ) ^ ℓ = (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ (ℓ - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, show (1 - 2 / (ℓ : ℝ)) ^ (ℓ - 2) =
        ((ℓ : ℝ) - 2) ^ (ℓ - 2) / (ℓ : ℝ) ^ (ℓ - 2) by
      rw [← div_pow]; congr 1; field_simp [hℓpos.ne']]
    field_simp [hℓpos.ne']
  rw [hd1, hd2, hd3]; field_simp [hℓpos.ne']; ring

end ExpAndLimit

/-! ### 2. Minimal Hitting Sets, Private-List Criterion, `τ`, `δ`, and Relabeling Invariance -/

section HittingSetAPI

variable {α : Type*} [DecidableEq α] {r : ℕ}

lemma mem_minimalHittingSets {A : Fin r → Finset α} {T : Finset α} :
    T ∈ minimalHittingSets A ↔ IsMinimalHittingSet A T := by
  unfold minimalHittingSets
  simp only [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

lemma isMinimalHittingSet_iff_private {A : Fin r → Finset α} {T : Finset α} :
    IsMinimalHittingSet A T ↔
      IsHittingSet A T ∧ ∀ c ∈ T, ∃ i : Fin r, T ∩ A i = {c} := by
  constructor
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun c hc => ?_⟩
    have hnot := hmin (T.erase c) (mem_ssubsets.mpr (erase_ssubset hc))
    unfold IsHittingSet at hnot; push Not at hnot
    obtain ⟨i, hi⟩ := hnot (Subset.trans (erase_subset c T) hT.1)
    refine ⟨i, Finset.ext fun x => ?_⟩
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hxT, hxA⟩; by_contra hxc
      exact Finset.notMem_empty x (hi ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hxc, hxT⟩, hxA⟩)
    · rintro rfl; refine ⟨hc, ?_⟩
      obtain ⟨y, hy⟩ := hT.2 i; obtain ⟨hyT, hyA⟩ := mem_inter.mp hy
      by_cases hyx : y = x
      · exact hyx ▸ hyA
      · exact False.elim (Finset.notMem_empty y (hi ▸ mem_inter.mpr ⟨mem_erase.mpr ⟨hyx, hyT⟩, hyA⟩))
  · rintro ⟨hT, hpriv⟩
    refine ⟨hT, fun T' hT' hhit => ?_⟩
    have hss : T' ⊂ T := mem_ssubsets.mp hT'
    obtain ⟨c, hcT, hcT'⟩ := exists_of_ssubset hss
    obtain ⟨i, hi⟩ := hpriv c hcT
    obtain ⟨x, hx⟩ := hhit.2 i; obtain ⟨hxT', hxA⟩ := mem_inter.mp hx
    have : x ∈ ({c} : Finset α) := hi ▸ mem_inter.mpr ⟨hss.1 hxT', hxA⟩
    exact hcT' (mem_singleton.mp this ▸ hxT')

lemma mem_minimalHittingSets_iff_private {A : Fin r → Finset α} {T : Finset α} :
    T ∈ minimalHittingSets A ↔
      IsHittingSet A T ∧ ∀ c ∈ T, ∃ i : Fin r, T ∩ A i = {c} :=
  mem_minimalHittingSets.trans isMinimalHittingSet_iff_private

lemma exists_minimalHittingSet_subset {A : Fin r → Finset α} {T : Finset α}
    (hT : IsHittingSet A T) :
    ∃ M ∈ minimalHittingSets A, M ⊆ T := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hmin : ∀ T' ∈ T.ssubsets, ¬ IsHittingSet A T'
    · exact ⟨T, mem_minimalHittingSets.mpr ⟨hT, hmin⟩, Subset.rfl⟩
    · push Not at hmin
      obtain ⟨T', hT'ss, hT'hit⟩ := hmin
      have hss : T' ⊂ T := mem_ssubsets.mp hT'ss
      obtain ⟨M, hM, hMT'⟩ := ih T'.card (hn ▸ card_lt_card hss) hT'hit rfl
      exact ⟨M, hM, Subset.trans hMT' hss.1⟩

lemma colorSet_isHittingSet {A : Fin r → Finset α} (hA : AllNonempty A) :
    IsHittingSet A (colorSet A) :=
  ⟨Subset.rfl, fun i => let ⟨c, hc⟩ := hA i; ⟨c, mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hc⟩, hc⟩⟩⟩

lemma minimalHittingSets_nonempty {A : Fin r → Finset α} (hA : AllNonempty A) :
    (minimalHittingSets A).Nonempty :=
  let ⟨M, hM, _⟩ := exists_minimalHittingSet_subset (colorSet_isHittingSet hA); ⟨M, hM⟩

lemma tau_le_card {A : Fin r → Finset α} {T : Finset α} (hT : T ∈ minimalHittingSets A) :
    tau A ≤ T.card := Nat.sInf_le ⟨T, hT, rfl⟩

lemma exists_min_hittingSet {A : Fin r → Finset α} (hA : AllNonempty A) :
    ∃ T ∈ minimalHittingSets A, T.card = tau A :=
  let ⟨M, hM⟩ := minimalHittingSets_nonempty hA
  Nat.sInf_mem (s := { k : ℕ | ∃ T ∈ minimalHittingSets A, T.card = k }) ⟨M.card, M, hM, rfl⟩

lemma tau_le_of_isHittingSet {A : Fin r → Finset α} {T : Finset α} (hT : IsHittingSet A T) :
    tau A ≤ T.card :=
  let ⟨_, hM, hMT⟩ := exists_minimalHittingSet_subset hT
  le_trans (tau_le_card hM) (card_le_card hMT)

lemma tau_le_of_hits_all {A : Fin r → Finset α} {T : Finset α}
    (hT : ∀ i : Fin r, (T ∩ A i).Nonempty) :
    tau A ≤ T.card := by
  have hhit : IsHittingSet A (T ∩ colorSet A) := by
    refine ⟨inter_subset_right, fun i => ?_⟩
    obtain ⟨c, hc⟩ := hT i; obtain ⟨hcT, hcA⟩ := mem_inter.mp hc
    exact ⟨c, mem_inter.mpr ⟨mem_inter.mpr ⟨hcT, mem_biUnion.mpr ⟨i, mem_univ i, hcA⟩⟩, hcA⟩⟩
  exact le_trans (tau_le_of_isHittingSet hhit) (card_le_card inter_subset_left)

lemma card_le_of_mem_minimalHittingSets {A : Fin r → Finset α} {T : Finset α}
    (hT : T ∈ minimalHittingSets A) : T.card ≤ r := by
  obtain ⟨_, hpriv⟩ := mem_minimalHittingSets_iff_private.mp hT
  choose f hf using hpriv
  have hinj : ∀ (c₁ : α) (hc₁ : c₁ ∈ T) (c₂ : α) (hc₂ : c₂ ∈ T), f c₁ hc₁ = f c₂ hc₂ → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 := hf c₁ hc₁; rw [heq] at h1
    exact singleton_injective (h1.symm.trans (hf c₂ hc₂))
  have hcard : T.card = (T.attach.image (fun x => f x.1 x.2)).card := by
    rw [card_image_of_injective]
    · simp
    · intro x y hxy; exact Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy)
  rw [hcard]; exact le_trans (card_le_univ _) (by simp)

lemma tau_le_length {A : Fin r → Finset α} (hA : AllNonempty A) : tau A ≤ r :=
  let ⟨_, hT, hcard⟩ := exists_min_hittingSet hA; hcard ▸ card_le_of_mem_minimalHittingSets hT

lemma hittingWeight_nonneg {A : Fin r → Finset α} (s : ℕ) : 0 ≤ hittingWeight s A :=
  sum_nonneg (fun _ _ => by positivity)

omit [DecidableEq α] in
lemma isUniform_allNonempty {s : ℕ} {A : Fin r → Finset α} (hs : 1 ≤ s) (hU : IsUniform s A) :
    AllNonempty A := fun i => card_pos.mp (by rw [hU i]; omega)

lemma colorSet_comp_equiv {r' : ℕ} (e : Fin r' ≃ Fin r) (A : Fin r → Finset α) :
    colorSet (A ∘ e) = colorSet A := by
  ext c; simp only [colorSet, mem_biUnion, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩

lemma isHittingSet_comp_equiv {r' : ℕ} (e : Fin r' ≃ Fin r) (A : Fin r → Finset α)
    (T : Finset α) : IsHittingSet (A ∘ e) T ↔ IsHittingSet A T := by
  unfold IsHittingSet; rw [colorSet_comp_equiv]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i => by simpa using h2 (e.symm i)⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun j => h2 (e j)⟩⟩

lemma minimalHittingSets_comp_equiv {r' : ℕ} (e : Fin r' ≃ Fin r) (A : Fin r → Finset α) :
    minimalHittingSets (A ∘ e) = minimalHittingSets A := by
  ext T; simp only [mem_minimalHittingSets, IsMinimalHittingSet, isHittingSet_comp_equiv]

lemma tau_comp_equiv {r' : ℕ} (e : Fin r' ≃ Fin r) (A : Fin r → Finset α) :
    tau (A ∘ e) = tau A := by unfold tau; rw [minimalHittingSets_comp_equiv]

lemma deficit_comp_equiv {r' : ℕ} (e : Fin r' ≃ Fin r) (A : Fin r → Finset α) :
    deficit (A ∘ e) = deficit A := by
  unfold deficit
  have hr : r' = r := by simpa using Fintype.card_congr e
  rw [tau_comp_equiv, hr]

lemma hittingWeight_comp_equiv {r' : ℕ} (e : Fin r' ≃ Fin r) (s : ℕ) (A : Fin r → Finset α) :
    hittingWeight s (A ∘ e) = hittingWeight s A := by
  unfold hittingWeight; rw [minimalHittingSets_comp_equiv]

lemma colorSet_map_emb {β : Type*} [DecidableEq β] (f : α ↪ β) (A : Fin r → Finset α) :
    colorSet (fun i => (A i).map f) = (colorSet A).map f := by
  ext b; simp only [colorSet, mem_biUnion, mem_univ, true_and, Finset.mem_map]
  exact ⟨fun ⟨i, a, ha, h⟩ => ⟨a, ⟨i, ha⟩, h⟩, fun ⟨a, ⟨i, ha⟩, h⟩ => ⟨i, a, ha, h⟩⟩

lemma minimalHittingSets_map_emb {β : Type*} [DecidableEq β] (f : α ↪ β)
    (A : Fin r → Finset α) :
    minimalHittingSets (fun i => (A i).map f) =
      (minimalHittingSets A).image (fun T => T.map f) := by
  have hhit : ∀ T : Finset α,
      IsHittingSet (fun i => (A i).map f) (T.map f) ↔ IsHittingSet A T := by
    intro T; unfold IsHittingSet; rw [colorSet_map_emb, map_subset_map]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, fun i => ?_⟩
      obtain ⟨b, hb⟩ := h2 i; obtain ⟨hb1, hb2⟩ := mem_inter.mp hb
      obtain ⟨a1, ha1, rfl⟩ := Finset.mem_map.mp hb1; obtain ⟨a2, ha2, heq⟩ := Finset.mem_map.mp hb2
      exact ⟨a1, mem_inter.mpr ⟨ha1, f.injective heq ▸ ha2⟩⟩
    · rintro ⟨h1, h2⟩; refine ⟨h1, fun i => ?_⟩
      obtain ⟨a, ha⟩ := h2 i; obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
      exact ⟨f a, mem_inter.mpr ⟨Finset.mem_map.mpr ⟨a, ha1, rfl⟩, Finset.mem_map.mpr ⟨a, ha2, rfl⟩⟩⟩
  ext S; simp only [mem_minimalHittingSets, mem_image]
  constructor
  · intro hS
    have hSsub : S ⊆ (colorSet A).map f := colorSet_map_emb f A ▸ hS.1.1
    let T : Finset α := (colorSet A).filter (fun a => f a ∈ S)
    have hTmap : T.map f = S := by
      ext b; simp only [T, Finset.mem_map, mem_filter]
      exact ⟨fun ⟨a, ⟨_, ha⟩, h⟩ => h ▸ ha,
             fun hb => let ⟨a, ha, h⟩ := Finset.mem_map.mp (hSsub hb); ⟨a, ⟨ha, h.symm ▸ hb⟩, h⟩⟩
    refine ⟨T, ⟨(hhit T).mp (hTmap.symm ▸ hS.1), fun T' hT' hT'hit => ?_⟩, hTmap⟩
    exact hS.2 (T'.map f) (mem_ssubsets.mpr (hTmap ▸ map_ssubset_map.mpr (mem_ssubsets.mp hT')))
      ((hhit T').mpr hT'hit)
  · rintro ⟨T, hT, rfl⟩
    refine ⟨(hhit T).mpr hT.1, fun S' hS' hS'hit => ?_⟩
    have hss : S' ⊂ T.map f := mem_ssubsets.mp hS'
    let T' : Finset α := T.filter (fun a => f a ∈ S')
    have hT'map : T'.map f = S' := by
      ext b; simp only [T', Finset.mem_map, mem_filter]
      exact ⟨fun ⟨a, ⟨_, ha⟩, h⟩ => h ▸ ha,
             fun hb => let ⟨a, ha, h⟩ := Finset.mem_map.mp (hss.1 hb); ⟨a, ⟨ha, h.symm ▸ hb⟩, h⟩⟩
    have hT'ss : T' ⊂ T := by rw [← map_ssubset_map (f := f), hT'map]; exact hss
    exact hT.2 T' (mem_ssubsets.mpr hT'ss) ((hhit T').mp (hT'map.symm ▸ hS'hit))

lemma tau_map_emb {β : Type*} [DecidableEq β] (f : α ↪ β) (A : Fin r → Finset α) :
    tau (fun i => (A i).map f) = tau A := by
  unfold tau; congr 1; ext k
  simp only [Set.mem_ofPred_eq, minimalHittingSets_map_emb, mem_image]
  exact ⟨fun ⟨_, ⟨T, hT, rfl⟩, h⟩ => ⟨T, hT, (card_map f).symm.trans h⟩,
         fun ⟨T, hT, h⟩ => ⟨T.map f, ⟨T, hT, rfl⟩, (card_map f).trans h⟩⟩

lemma deficit_map_emb {β : Type*} [DecidableEq β] (f : α ↪ β) (A : Fin r → Finset α) :
    deficit (fun i => (A i).map f) = deficit A := by unfold deficit; rw [tau_map_emb]

lemma hittingWeight_map_emb {β : Type*} [DecidableEq β] (f : α ↪ β) (s : ℕ)
    (A : Fin r → Finset α) :
    hittingWeight s (fun i => (A i).map f) = hittingWeight s A := by
  unfold hittingWeight
  rw [minimalHittingSets_map_emb, sum_image (fun _ _ _ _ h => map_injective f h)]
  exact sum_congr rfl (fun T _ => by rw [card_map])

end HittingSetAPI

/-! ### 3. Disjoint-Union Factorization & Pairwise-Disjoint Weight -/

section DisjointUnion

variable {α : Type*} [DecidableEq α]

lemma colorSet_append {r₁ r₂ : ℕ} (A₁ : Fin r₁ → Finset α) (A₂ : Fin r₂ → Finset α) :
    colorSet (Fin.append A₁ A₂) = colorSet A₁ ∪ colorSet A₂ := by
  ext c; simp only [colorSet, mem_union, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.addCases (fun i₁ h => Or.inl ⟨i₁, by simpa [Fin.append_left] using h⟩)
      (fun i₂ h => Or.inr ⟨i₂, by simpa [Fin.append_right] using h⟩) i hi
  · rintro (⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩)
    · exact ⟨Fin.castAdd r₂ i₁, by simpa [Fin.append_left] using hi₁⟩
    · exact ⟨Fin.natAdd r₁ i₂, by simpa [Fin.append_right] using hi₂⟩

lemma minimalHittingSets_append {r₁ r₂ : ℕ}
    (A₁ : Fin r₁ → Finset α) (A₂ : Fin r₂ → Finset α)
    (hdisj : Disjoint (colorSet A₁) (colorSet A₂)) :
    minimalHittingSets (Fin.append A₁ A₂) =
      (minimalHittingSets A₁ ×ˢ minimalHittingSets A₂).image (fun p => p.1 ∪ p.2) := by
  ext T; simp only [mem_minimalHittingSets_iff_private, mem_image, mem_product]
  constructor
  · rintro ⟨⟨hTsub, hThit⟩, hTpriv⟩
    let T₁ := T ∩ colorSet A₁
    let T₂ := T ∩ colorSet A₂
    have hTunion : T₁ ∪ T₂ = T := by
      rw [← inter_union_distrib_left, ← colorSet_append]; exact inter_eq_left.mpr hTsub
    have hhit₁ : IsHittingSet A₁ T₁ := by
      refine ⟨inter_subset_right, fun i₁ => ?_⟩
      obtain ⟨c, hc⟩ := hThit (Fin.castAdd r₂ i₁)
      rw [Fin.append_left] at hc; obtain ⟨hcT, hcA⟩ := mem_inter.mp hc
      exact ⟨c, mem_inter.mpr ⟨mem_inter.mpr ⟨hcT, mem_biUnion.mpr ⟨i₁, mem_univ _, hcA⟩⟩, hcA⟩⟩
    have hhit₂ : IsHittingSet A₂ T₂ := by
      refine ⟨inter_subset_right, fun i₂ => ?_⟩
      obtain ⟨c, hc⟩ := hThit (Fin.natAdd r₁ i₂)
      rw [Fin.append_right] at hc; obtain ⟨hcT, hcA⟩ := mem_inter.mp hc
      exact ⟨c, mem_inter.mpr ⟨mem_inter.mpr ⟨hcT, mem_biUnion.mpr ⟨i₂, mem_univ _, hcA⟩⟩, hcA⟩⟩
    have hpriv₁ : ∀ c ∈ T₁, ∃ i₁ : Fin r₁, T₁ ∩ A₁ i₁ = {c} := by
      intro c hc; obtain ⟨hcT, hcU₁⟩ := mem_inter.mp hc; obtain ⟨i, hi⟩ := hTpriv c hcT
      refine Fin.addCases (fun i₁ hi₁ => ⟨i₁, ?_⟩) (fun i₂ hi₂ => False.elim ?_) i hi
      · rw [Fin.append_left] at hi₁
        have hsub : A₁ i₁ ⊆ colorSet A₁ := subset_biUnion_of_mem A₁ (mem_univ i₁)
        have hEq : T₁ ∩ A₁ i₁ = T ∩ A₁ i₁ := by
          ext x; simp only [T₁, mem_inter]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hsub h3⟩, h3⟩⟩
        rw [hEq, hi₁]
      · rw [Fin.append_right] at hi₂
        have hcA₂ : c ∈ A₂ i₂ := (mem_inter.mp (hi₂ ▸ mem_singleton_self c)).2
        exact Finset.disjoint_left.mp hdisj hcU₁ (mem_biUnion.mpr ⟨i₂, mem_univ _, hcA₂⟩)
    have hpriv₂ : ∀ c ∈ T₂, ∃ i₂ : Fin r₂, T₂ ∩ A₂ i₂ = {c} := by
      intro c hc; obtain ⟨hcT, hcU₂⟩ := mem_inter.mp hc; obtain ⟨i, hi⟩ := hTpriv c hcT
      refine Fin.addCases (fun i₁ hi₁ => False.elim ?_) (fun i₂ hi₂ => ⟨i₂, ?_⟩) i hi
      · rw [Fin.append_left] at hi₁
        have hcA₁ : c ∈ A₁ i₁ := (mem_inter.mp (hi₁ ▸ mem_singleton_self c)).2
        exact Finset.disjoint_right.mp hdisj hcU₂ (mem_biUnion.mpr ⟨i₁, mem_univ _, hcA₁⟩)
      · rw [Fin.append_right] at hi₂
        have hsub : A₂ i₂ ⊆ colorSet A₂ := subset_biUnion_of_mem A₂ (mem_univ i₂)
        have hEq : T₂ ∩ A₂ i₂ = T ∩ A₂ i₂ := by
          ext x; simp only [T₂, mem_inter]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, hsub h3⟩, h3⟩⟩
        rw [hEq, hi₂]
    exact ⟨(T₁, T₂), ⟨⟨hhit₁, hpriv₁⟩, ⟨hhit₂, hpriv₂⟩⟩, hTunion⟩
  · rintro ⟨⟨T₁, T₂⟩, ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩, rfl⟩
    dsimp only at h1 hp1 h2 hp2 ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [colorSet_append]; exact union_subset_union h1.1 h2.1
    · intro i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · rw [Fin.append_left]; obtain ⟨c, hc⟩ := h1.2 i₁
        exact ⟨c, mem_inter.mpr ⟨mem_union_left T₂ (mem_inter.mp hc).1, (mem_inter.mp hc).2⟩⟩
      · rw [Fin.append_right]; obtain ⟨c, hc⟩ := h2.2 i₂
        exact ⟨c, mem_inter.mpr ⟨mem_union_right T₁ (mem_inter.mp hc).1, (mem_inter.mp hc).2⟩⟩
    · intro c hc
      rcases mem_union.mp hc with hc₁ | hc₂
      · obtain ⟨i₁, hi₁⟩ := hp1 c hc₁; refine ⟨Fin.castAdd r₂ i₁, ?_⟩
        rw [Fin.append_left]
        have hd2 : Disjoint T₂ (A₁ i₁) :=
          Disjoint.mono h2.1 (subset_biUnion_of_mem A₁ (mem_univ i₁)) hdisj.symm
        rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd2, union_empty, hi₁]
      · obtain ⟨i₂, hi₂⟩ := hp2 c hc₂; refine ⟨Fin.natAdd r₁ i₂, ?_⟩
        rw [Fin.append_right]
        have hd1 : Disjoint T₁ (A₂ i₂) :=
          Disjoint.mono h1.1 (subset_biUnion_of_mem A₂ (mem_univ i₂)) hdisj
        rw [union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd1, empty_union, hi₂]

lemma tau_append {r₁ r₂ : ℕ}
    (A₁ : Fin r₁ → Finset α) (A₂ : Fin r₂ → Finset α)
    (h1 : AllNonempty A₁) (h2 : AllNonempty A₂)
    (hdisj : Disjoint (colorSet A₁) (colorSet A₂)) :
    tau (Fin.append A₁ A₂) = tau A₁ + tau A₂ := by
  have h12 : AllNonempty (Fin.append A₁ A₂) :=
    fun i => Fin.addCases (fun i₁ => by simpa using h1 i₁) (fun i₂ => by simpa using h2 i₂) i
  apply le_antisymm
  · obtain ⟨T₁, hT₁, hc₁⟩ := exists_min_hittingSet h1
    obtain ⟨T₂, hT₂, hc₂⟩ := exists_min_hittingSet h2
    have hmem : T₁ ∪ T₂ ∈ minimalHittingSets (Fin.append A₁ A₂) := by
      rw [minimalHittingSets_append A₁ A₂ hdisj]
      exact mem_image.mpr ⟨(T₁, T₂), mem_product.mpr ⟨hT₁, hT₂⟩, rfl⟩
    have hdt : Disjoint T₁ T₂ :=
      Disjoint.mono (mem_minimalHittingSets.mp hT₁).1.1 (mem_minimalHittingSets.mp hT₂).1.1 hdisj
    calc tau (Fin.append A₁ A₂) ≤ (T₁ ∪ T₂).card := tau_le_card hmem
      _ = T₁.card + T₂.card := card_union_of_disjoint hdt
      _ = tau A₁ + tau A₂ := by rw [hc₁, hc₂]
  · obtain ⟨T, hT, hc⟩ := exists_min_hittingSet h12
    rw [minimalHittingSets_append A₁ A₂ hdisj] at hT
    obtain ⟨⟨T₁, T₂⟩, hp, rfl⟩ := mem_image.mp hT
    obtain ⟨hT₁, hT₂⟩ := mem_product.mp hp
    have hdt : Disjoint T₁ T₂ :=
      Disjoint.mono (mem_minimalHittingSets.mp hT₁).1.1 (mem_minimalHittingSets.mp hT₂).1.1 hdisj
    rw [← hc, card_union_of_disjoint hdt]
    exact Nat.add_le_add (tau_le_card hT₁) (tau_le_card hT₂)

lemma deficit_append {r₁ r₂ : ℕ}
    (A₁ : Fin r₁ → Finset α) (A₂ : Fin r₂ → Finset α)
    (h1 : AllNonempty A₁) (h2 : AllNonempty A₂)
    (hdisj : Disjoint (colorSet A₁) (colorSet A₂)) :
    deficit (Fin.append A₁ A₂) = deficit A₁ + deficit A₂ := by
  unfold deficit; rw [tau_append A₁ A₂ h1 h2 hdisj]
  have ht1 := tau_le_length h1; have ht2 := tau_le_length h2; omega

lemma hittingWeight_append {r₁ r₂ : ℕ} (s : ℕ)
    (A₁ : Fin r₁ → Finset α) (A₂ : Fin r₂ → Finset α)
    (hdisj : Disjoint (colorSet A₁) (colorSet A₂)) :
    hittingWeight s (Fin.append A₁ A₂) = hittingWeight s A₁ * hittingWeight s A₂ := by
  unfold hittingWeight
  rw [minimalHittingSets_append A₁ A₂ hdisj, sum_image]
  · rw [sum_product, sum_mul]
    refine sum_congr rfl (fun T₁ hT₁ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun T₂ hT₂ => ?_)
    have hdt : Disjoint T₁ T₂ :=
      Disjoint.mono (mem_minimalHittingSets.mp hT₁).1.1 (mem_minimalHittingSets.mp hT₂).1.1 hdisj
    rw [card_union_of_disjoint hdt, pow_add, mul_inv]
  · rintro ⟨T₁, T₂⟩ hp₁ ⟨S₁, S₂⟩ hp₂ heq
    obtain ⟨hT₁, hT₂⟩ := mem_product.mp hp₁; obtain ⟨hS₁, hS₂⟩ := mem_product.mp hp₂
    dsimp only at hT₁ hT₂ hS₁ hS₂ heq
    have ht1 := (mem_minimalHittingSets.mp hT₁).1.1; have ht2 := (mem_minimalHittingSets.mp hT₂).1.1
    have hs1 := (mem_minimalHittingSets.mp hS₁).1.1; have hs2 := (mem_minimalHittingSets.mp hS₂).1.1
    have h1 : T₁ = S₁ := by
      have h := congrArg (· ∩ colorSet A₁) heq
      rwa [union_inter_distrib_right, union_inter_distrib_right,
           inter_eq_left.mpr ht1, inter_eq_left.mpr hs1,
           Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left ht2 hdisj.symm),
           Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hs2 hdisj.symm),
           union_empty, union_empty] at h
    have h2 : T₂ = S₂ := by
      have h := congrArg (· ∩ colorSet A₂) heq
      rwa [union_inter_distrib_right, union_inter_distrib_right,
           inter_eq_left.mpr ht2, inter_eq_left.mpr hs2,
           Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left ht1 hdisj),
           Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hs1 hdisj),
           empty_union, empty_union] at h
    exact Prod.ext h1 h2

lemma hittingWeight_singleton {s : ℕ} (hs : 1 ≤ s) (A : Fin 1 → Finset α)
    (hU : IsUniform s A) : hittingWeight s A = 1 := by
  have hsets : minimalHittingSets A = (A 0).image (fun c => ({c} : Finset α)) := by
    ext T; simp only [mem_minimalHittingSets_iff_private, mem_image]
    constructor
    · rintro ⟨⟨_, hhit⟩, hpriv⟩
      obtain ⟨c, hc⟩ := hhit 0; obtain ⟨hcT, hcA⟩ := mem_inter.mp hc
      refine ⟨c, hcA, (Finset.ext fun x => ?_).symm⟩
      simp only [mem_singleton]
      refine ⟨fun hx => ?_, fun h => h ▸ hcT⟩
      obtain ⟨i, hi⟩ := hpriv x hx; rw [Subsingleton.elim i 0] at hi
      exact (mem_singleton.mp (hi ▸ mem_inter.mpr ⟨hcT, hcA⟩)).symm
    · rintro ⟨c, hcA, rfl⟩
      refine ⟨⟨fun x hx => mem_biUnion.mpr ⟨0, mem_univ _, mem_singleton.mp hx ▸ hcA⟩,
               fun i => ⟨c, mem_inter.mpr ⟨mem_singleton_self c, Subsingleton.elim i 0 ▸ hcA⟩⟩⟩,
              fun x hx => ⟨0, Finset.ext fun y => ?_⟩⟩
      have hxc : x = c := mem_singleton.mp hx
      subst hxc
      simp only [mem_inter, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hcA⟩⟩
  unfold hittingWeight
  rw [hsets, sum_image (fun _ _ _ _ h => singleton_injective h)]
  simp only [card_singleton, pow_one, sum_const, nsmul_eq_mul, hU 0]
  exact mul_inv_cancel₀ (by positivity)

lemma pairwise_disjoint_weight_one {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (hU : IsUniform s A) (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (A i) (A j)) :
    hittingWeight s A = 1 := by
  induction r with
  | zero =>
    have hsets : minimalHittingSets A = {∅} := by
      ext T; simp only [mem_minimalHittingSets_iff_private, mem_singleton]
      exact ⟨fun ⟨_, hp⟩ => by
        by_contra hne; obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.mpr hne
        exact (hp c hc).choose.elim0,
        fun h => h ▸ ⟨⟨empty_subset _, fun i => i.elim0⟩, fun _ hc => (notMem_empty _ hc).elim⟩⟩
    unfold hittingWeight; rw [hsets]; simp
  | succ k ih =>
    let A₁ : Fin k → Finset α := fun i => A i.castSucc
    let A₂ : Fin 1 → Finset α := fun _ => A (Fin.last k)
    have hEq : A = Fin.append A₁ A₂ := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show Fin.last k = Fin.natAdd k (0 : Fin 1) from rfl, Fin.append_right]; rfl
      · simp [A₁, Fin.castSucc, Fin.append_left]
    have hd : Disjoint (colorSet A₁) (colorSet A₂) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨i₁, _, hi₁⟩ := mem_biUnion.mp hc1; obtain ⟨i₂, _, hi₂⟩ := mem_biUnion.mp hc2
      exact Finset.disjoint_left.mp (hdisj i₁.castSucc (Fin.last k) (Fin.castSucc_lt_last i₁).ne)
        hi₁ hi₂
    rw [hEq, hittingWeight_append s A₁ A₂ hd,
        ih A₁ (fun i => hU i.castSucc) (fun i j hij => hdisj _ _ (by simpa using hij)),
        hittingWeight_singleton hs A₂ (fun _ => hU (Fin.last k)), mul_one]

end DisjointUnion

/-! ### 4. Theorem 2.2 (`thm:weighted`) by Strong Induction & Covering Lower Bound -/

section WeightedExtension

variable {α : Type*} [DecidableEq α] {r : ℕ}

lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (t : ι → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hle : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← sum_union_inter]
      linarith [sum_nonneg (s := t a ∩ s.biUnion t) (fun b _ => hf b)]
    linarith

/-- **Theorem 2.2 (`arXiv:2612.00371v1` `eq:extension`):** Strong-induction proof requiring zero
    probability or measure theory: for every `s`-uniform family `A` (`s ≥ 1`) and `C : Finset α`,
    `∑_{T ∈ ℋ(A), C ⊆ T} s^{|C| - |T|} ≤ 1`. -/
theorem weighted_extension_le_one {s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (hU : IsUniform s A) (C : Finset α) :
    ∑ T ∈ (minimalHittingSets A).filter (fun T => C ⊆ T),
        ((s : ℝ) ^ (T.card - C.card))⁻¹ ≤ 1 := by
  induction hn : (Finset.univ.filter (fun i : Fin r => Disjoint C (A i))).card
      using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h0 : (Finset.univ.filter (fun i : Fin r => Disjoint C (A i))).Nonempty
    · obtain ⟨i₀, hi₀⟩ := h0
      have hdisjC : Disjoint C (A i₀) := (mem_filter.mp hi₀).2
      have hsub : (minimalHittingSets A).filter (fun T => C ⊆ T) ⊆
          (A i₀).biUnion (fun c => (minimalHittingSets A).filter (fun T => insert c C ⊆ T)) := by
        intro T hT; obtain ⟨hTm, hCT⟩ := mem_filter.mp hT
        obtain ⟨c, hc⟩ := (mem_minimalHittingSets.mp hTm).1.2 i₀
        obtain ⟨hcT, hcA⟩ := mem_inter.mp hc
        exact mem_biUnion.mpr ⟨c, hcA, mem_filter.mpr ⟨hTm, insert_subset hcT hCT⟩⟩
      have hle1 : ∑ T ∈ (minimalHittingSets A).filter (fun T => C ⊆ T),
            ((s : ℝ) ^ (T.card - C.card))⁻¹ ≤
          ∑ c ∈ A i₀, ∑ T ∈ (minimalHittingSets A).filter (fun T => insert c C ⊆ T),
            ((s : ℝ) ^ (T.card - C.card))⁻¹ :=
        le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
          (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
      have hterm : ∀ c ∈ A i₀,
          ∑ T ∈ (minimalHittingSets A).filter (fun T => insert c C ⊆ T),
              ((s : ℝ) ^ (T.card - C.card))⁻¹ ≤ (s : ℝ)⁻¹ := by
        intro c hcA
        have hcnotC : c ∉ C := Finset.disjoint_right.mp hdisjC hcA
        have hcard_ins : (insert c C).card = C.card + 1 := card_insert_of_notMem hcnotC
        have hdrop : (Finset.univ.filter (fun i : Fin r => Disjoint (insert c C) (A i))).card < n := by
          rw [← hn]; apply card_lt_card; rw [ssubset_iff_of_subset]
          · refine ⟨i₀, hi₀, ?_⟩
            simp only [mem_filter, mem_univ, true_and]
            exact fun hd => Finset.disjoint_left.mp hd (mem_insert_self c C) hcA
          · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
            exact Disjoint.mono_left (subset_insert c C) hi
        have hih := ih _ hdrop (insert c C) rfl
        have hrew : ∑ T ∈ (minimalHittingSets A).filter (fun T => insert c C ⊆ T),
              ((s : ℝ) ^ (T.card - C.card))⁻¹ =
            (s : ℝ)⁻¹ * ∑ T ∈ (minimalHittingSets A).filter (fun T => insert c C ⊆ T),
              ((s : ℝ) ^ (T.card - (insert c C).card))⁻¹ := by
          rw [mul_sum]
          refine sum_congr rfl (fun T hT => ?_)
          have hleT : C.card + 1 ≤ T.card := hcard_ins ▸ card_le_card (mem_filter.mp hT).2
          have hdiff : T.card - C.card = (T.card - (insert c C).card) + 1 := by omega
          rw [hdiff, pow_succ, mul_inv, mul_comm]
        rw [hrew]; exact mul_le_of_le_one_right (by positivity) hih
      calc
        _ ≤ ∑ c ∈ A i₀, (s : ℝ)⁻¹ := le_trans hle1 (sum_le_sum hterm)
        _ = (A i₀).card * (s : ℝ)⁻¹ := by simp [sum_const, nsmul_eq_mul]
        _ = 1 := by rw [hU i₀]; exact mul_inv_cancel₀ (by positivity)
    · have hhitC : ∀ i : Fin r, (C ∩ A i).Nonempty := by
        intro i; by_contra hemp
        exact h0 ⟨i, mem_filter.mpr ⟨mem_univ i,
          Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp)⟩⟩
      have hsub : (minimalHittingSets A).filter (fun T => C ⊆ T) ⊆ {C} := by
        intro T hT; obtain ⟨hTm, hCT⟩ := mem_filter.mp hT
        have hChit : IsHittingSet A C :=
          ⟨Subset.trans hCT (mem_minimalHittingSets.mp hTm).1.1, hhitC⟩
        by_contra hne
        have hss : C ⊂ T := Finset.ssubset_iff_subset_ne.mpr
          ⟨hCT, fun heq => hne (mem_singleton.mpr heq.symm)⟩
        exact (mem_minimalHittingSets.mp hTm).2 C (mem_ssubsets.mpr hss) hChit
      calc
        ∑ T ∈ (minimalHittingSets A).filter (fun T => C ⊆ T), ((s : ℝ) ^ (T.card - C.card))⁻¹
            ≤ ∑ T ∈ ({C} : Finset (Finset α)), ((s : ℝ) ^ (T.card - C.card))⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 1 := by simp

/-- **Lemma 2.1 + Theorem 2.2 (`lem:criterion` + `eq:weighted`):** Any non-`ℓ`-choosable
    complete bipartite graph `K_{ℓ+k, n}` (`ℓ ≥ 1`) yields an `ℓ`-uniform family `L_M` of
    `ℓ + k` lists with `deficit L_M ≤ k` and `ℓ^ℓ · W_ℓ(L_M) ≤ n`. -/
theorem bipartite_nonchoosable_lower_bound {k ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hnot : ¬ IsChoosableBipartite (ℓ + k) n ℓ) :
    ∃ L_M : Fin (ℓ + k) → Finset ℕ,
      IsUniform ℓ L_M ∧ deficit L_M ≤ k ∧
      (ℓ : ℝ) ^ ℓ * hittingWeight ℓ L_M ≤ (n : ℝ) := by
  unfold IsChoosableBipartite at hnot; push Not at hnot
  obtain ⟨L_M, L_N, hLM, hLN, hfail⟩ := hnot
  have hcov : ∀ T ∈ minimalHittingSets L_M, ∃ j : Fin n, L_N j ⊆ T := by
    intro T hT; by_contra hno; push Not at hno
    choose c_M hc_M using (mem_minimalHittingSets.mp hT).1.2
    choose c_N hc_N using fun j : Fin n => sdiff_nonempty.mpr (hno j)
    obtain ⟨i, j, hij⟩ := hfail c_M c_N
      (fun i => (mem_inter.mp (hc_M i)).2) (fun j => (mem_sdiff.mp (hc_N j)).1)
    exact (mem_sdiff.mp (hc_N j)).2 (hij ▸ (mem_inter.mp (hc_M i)).1)
  have htau_ge : ℓ ≤ tau L_M := by
    obtain ⟨T, hT, hcard⟩ := exists_min_hittingSet (isUniform_allNonempty hℓ hLM)
    obtain ⟨j, hj⟩ := hcov T hT
    calc ℓ = (L_N j).card := (hLN j).symm
      _ ≤ T.card := card_le_card hj
      _ = tau L_M := hcard
  refine ⟨L_M, hLM, by unfold deficit; omega, ?_⟩
  unfold hittingWeight; rw [mul_sum]
  have hsub : minimalHittingSets L_M ⊆
      Finset.univ.biUnion (fun j : Fin n => (minimalHittingSets L_M).filter (fun T => L_N j ⊆ T)) := by
    intro T hT; obtain ⟨j, hj⟩ := hcov T hT
    exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hT, hj⟩⟩
  have hterm_eq : ∀ (j : Fin n) (T : Finset ℕ),
      T ∈ (minimalHittingSets L_M).filter (fun T => L_N j ⊆ T) →
      (ℓ : ℝ) ^ ℓ * ((ℓ : ℝ) ^ T.card)⁻¹ = ((ℓ : ℝ) ^ (T.card - (L_N j).card))⁻¹ := by
    intro j T hT
    have hle : ℓ ≤ T.card := (hLN j) ▸ card_le_card (mem_filter.mp hT).2
    rw [hLN j]
    have hℓpos : (0 : ℝ) < ℓ := by positivity
    have hpow : (ℓ : ℝ) ^ T.card = (ℓ : ℝ) ^ ℓ * (ℓ : ℝ) ^ (T.card - ℓ) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_inv]; field_simp [hℓpos.ne']
  calc
    ∑ T ∈ minimalHittingSets L_M, (ℓ : ℝ) ^ ℓ * ((ℓ : ℝ) ^ T.card)⁻¹
        ≤ ∑ T ∈ Finset.univ.biUnion
            (fun j : Fin n => (minimalHittingSets L_M).filter (fun T => L_N j ⊆ T)),
            (ℓ : ℝ) ^ ℓ * ((ℓ : ℝ) ^ T.card)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ j : Fin n, ∑ T ∈ (minimalHittingSets L_M).filter (fun T => L_N j ⊆ T),
            (ℓ : ℝ) ^ ℓ * ((ℓ : ℝ) ^ T.card)⁻¹ :=
      sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
    _ = ∑ j : Fin n, ∑ T ∈ (minimalHittingSets L_M).filter (fun T => L_N j ⊆ T),
            ((ℓ : ℝ) ^ (T.card - (L_N j).card))⁻¹ :=
      sum_congr rfl (fun j _ => sum_congr rfl (fun T hT => hterm_eq j T hT))
    _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
      sum_le_sum (fun j _ => weighted_extension_le_one hℓ L_M hLM (L_N j))
    _ = (n : ℝ) := by simp

end WeightedExtension

/-! ### 5. ERT Non-Vacuity, Canonical `t_2(ℓ) ≤ U_2(ℓ)` & Squeeze Limit Bridge -/

section ThresholdBounds

open Filter Topology

lemma eq_of_mul_add_eq {a b c d ℓ : ℕ} (h : a * ℓ + b = c * ℓ + d) (hb : b < ℓ) (hd : d < ℓ) :
    a = c := by nlinarith

lemma card_block_image (i ℓ : ℕ) :
    ((Finset.range ℓ).image (fun j => i * ℓ + j)).card = ℓ := by
  rw [card_image_of_injective _ (fun a b h => by omega), card_range]

/-- **Erdős–Rubin–Taylor Non-Vacuity (`arXiv:2612.00371v1` §1):** `K_{ℓ+k, ℓ^ℓ}` is not
    `ℓ`-choosable for all `ℓ ≥ 1, k ≥ 0`. -/
theorem ert_nonchoosable (k ℓ : ℕ) (_hℓ : 1 ≤ ℓ) :
    ¬ IsChoosableBipartite (ℓ + k) (ℓ ^ ℓ) ℓ := by
  intro hch
  let L_M : Fin (ℓ + k) → Finset ℕ := fun idx =>
    if idx.val < ℓ then (Finset.range ℓ).image (fun j => idx.val * ℓ + j)
    else Finset.range ℓ
  have hLM : ∀ idx : Fin (ℓ + k), (L_M idx).card = ℓ := by
    intro idx; simp only [L_M]; split_ifs
    · exact card_block_image idx.val ℓ
    · exact card_range ℓ
  let e : Fin (ℓ ^ ℓ) ≃ (Fin ℓ → Fin ℓ) := (Fintype.equivFinOfCardEq (by simp)).symm
  let L_N : Fin (ℓ ^ ℓ) → Finset ℕ := fun j =>
    Finset.univ.image (fun i : Fin ℓ => i.val * ℓ + (e j i).val)
  have hLN : ∀ j : Fin (ℓ ^ ℓ), (L_N j).card = ℓ := by
    intro j
    rw [card_image_of_injective]
    · simp
    · intro i₁ i₂ heq
      exact Fin.ext (eq_of_mul_add_eq heq (e j i₁).isLt (e j i₂).isLt)
  obtain ⟨c_M, c_N, hcM, hcN, hproper⟩ := hch L_M L_N hLM hLN
  have hcoord : ∀ i : Fin ℓ, ∃ y : Fin ℓ, c_M ⟨i.val, by omega⟩ = i.val * ℓ + y.val := by
    intro i; have hm := hcM ⟨i.val, by omega⟩
    simp only [L_M, i.isLt, ↓reduceIte, mem_image, mem_range] at hm
    obtain ⟨y, hy, heq⟩ := hm; exact ⟨⟨y, hy⟩, heq.symm⟩
  choose f hf using hcoord
  let j₀ : Fin (ℓ ^ ℓ) := e.symm f
  obtain ⟨i, _, hi⟩ := mem_image.mp (hcN j₀)
  rw [e.apply_symm_apply f] at hi
  exact hproper ⟨i.val, by omega⟩ j₀ ((hf i).trans hi)

theorem choiceThreshold_bounds (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    1 ≤ choiceThreshold k ℓ ∧ choiceThreshold k ℓ ≤ ℓ ^ ℓ := by
  have hmem : ℓ ^ ℓ ∈ { n : ℕ | 1 ≤ n ∧ ¬ IsChoosableBipartite (ℓ + k) n ℓ } :=
    ⟨Nat.one_le_pow ℓ ℓ (by omega), ert_nonchoosable k ℓ hℓ⟩
  have hmin := Nat.sInf_mem (s := { n : ℕ | 1 ≤ n ∧ ¬ IsChoosableBipartite (ℓ + k) n ℓ }) ⟨ℓ ^ ℓ, hmem⟩
  exact ⟨hmin.1, Nat.sInf_le hmem⟩

lemma canonicalB2_uniform (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : IsUniform ℓ (canonicalB2 ℓ) := by
  intro idx; unfold canonicalB2
  split_ifs
  · exact card_block_image idx.val ℓ
  · rw [card_image_of_injective _ (fun a b h => by nlinarith), card_range]
  · rw [card_image_of_injective _ (fun a b h => by nlinarith), card_range]

lemma canonicalB2_deficit (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : deficit (canonicalB2 ℓ) = 2 := by
  have htau_ge : ℓ ≤ tau (canonicalB2 ℓ) := by
    obtain ⟨T, hT, hcard⟩ := exists_min_hittingSet (isUniform_allNonempty (by omega) (canonicalB2_uniform ℓ hℓ))
    rw [← hcard]
    have hdisj : ∀ i j : Fin ℓ, i ≠ j →
        Disjoint (canonicalB2 ℓ ⟨i.val, by omega⟩) (canonicalB2 ℓ ⟨j.val, by omega⟩) := by
      intro i j hij; rw [Finset.disjoint_left]; intro c h1 h2
      simp only [canonicalB2, i.isLt, j.isLt, ↓reduceIte, mem_image, mem_range] at h1 h2
      obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, heq⟩ := h2
      exact hij (Fin.ext (eq_of_mul_add_eq heq.symm ha hb))
    have hhit := (mem_minimalHittingSets.mp hT).1.2
    choose f hf using fun i : Fin ℓ => hhit ⟨i.val, by omega⟩
    have hinj : Function.Injective f := by
      intro i j hij; by_contra hne
      exact Finset.disjoint_left.mp (hdisj i j hne) (mem_inter.mp (hf i)).2 (hij ▸ (mem_inter.mp (hf j)).2)
    calc ℓ = (Finset.univ.image f).card := by rw [card_image_of_injective _ hinj]; simp
      _ ≤ T.card := card_le_card (image_subset_iff.mpr fun i _ => (mem_inter.mp (hf i)).1)
  have htau_le : tau (canonicalB2 ℓ) ≤ ℓ := by
    let T₀ : Finset ℕ := (Finset.univ : Finset (Fin ℓ)).image (fun i => if i.val = 1 then i.val * ℓ + 1 else i.val * ℓ)
    have hhit : ∀ idx : Fin (ℓ + 2), (T₀ ∩ canonicalB2 ℓ idx).Nonempty := by
      intro idx; unfold canonicalB2
      split_ifs with h1 h2
      · refine ⟨if idx.val = 1 then idx.val * ℓ + 1 else idx.val * ℓ, mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact mem_image.mpr ⟨⟨idx.val, h1⟩, mem_univ _, rfl⟩
        · split_ifs
          · exact mem_image.mpr ⟨1, mem_range.mpr (by omega), rfl⟩
          · exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
      · refine ⟨0 * ℓ, mem_inter.mpr ⟨?_, mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩⟩⟩
        exact mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, by simp⟩
      · refine ⟨1 * ℓ + 1, mem_inter.mpr ⟨?_, mem_image.mpr ⟨1, mem_range.mpr (by omega), rfl⟩⟩⟩
        exact mem_image.mpr ⟨⟨1, by omega⟩, mem_univ _, by simp⟩
    exact le_trans (tau_le_of_hits_all hhit) (le_trans card_image_le (by simp))
  unfold deficit; omega

/-- **Direct Canonical Upper Bound (`Theorem 3.2`):** For all `ℓ ≥ 3`, `K_{ℓ+2, U_2(ℓ)}` is not
    `ℓ`-choosable via the explicit `N(ℓ,2) + ℓ(ℓ-2)^{ℓ-2}` completion of `canonicalB2 ℓ`. -/
theorem canonicalB2_nonchoosable_U2 (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    ¬ IsChoosableBipartite (ℓ + 2) (U2 ℓ) ℓ := by
  intro hch
  let transSet (f : Fin ℓ → Fin ℓ) : Finset ℕ :=
    Finset.univ.image (fun i : Fin ℓ => i.val * ℓ + (f i).val)
  let GoodF : Finset (Fin ℓ → Fin ℓ) :=
    Finset.univ.filter (fun f => (∃ i : Fin ℓ, (f i).val = 0) ∧ (∃ j : Fin ℓ, (f j).val = 1))
  let C₁ : Finset (Finset ℕ) := GoodF.image transSet
  have hGoodF_card : GoodF.card = N2 ℓ := by
    let No0 : Finset (Fin ℓ → Fin ℓ) := Finset.univ.filter (fun f => ∀ i, (f i).val ≠ 0)
    let No1 : Finset (Fin ℓ → Fin ℓ) := Finset.univ.filter (fun f => ∀ i, (f i).val ≠ 1)
    have hNo0_card : No0.card = (ℓ - 1) ^ ℓ := by
      have hEq : No0 = Fintype.piFinset (fun _ : Fin ℓ => (Finset.univ : Finset (Fin ℓ)).erase ⟨0, by omega⟩) := by
        ext f; simp [No0, Fintype.mem_piFinset, Fin.ext_iff]
      rw [hEq, Fintype.card_piFinset]; simp [card_erase_of_mem (mem_univ _), prod_const]
    have hNo1_card : No1.card = (ℓ - 1) ^ ℓ := by
      have hEq : No1 = Fintype.piFinset (fun _ : Fin ℓ => (Finset.univ : Finset (Fin ℓ)).erase ⟨1, by omega⟩) := by
        ext f; simp [No1, Fintype.mem_piFinset, Fin.ext_iff]
      rw [hEq, Fintype.card_piFinset]; simp [card_erase_of_mem (mem_univ _), prod_const]
    have hNo01_card : (No0 ∩ No1).card = (ℓ - 2) ^ ℓ := by
      have hEq : No0 ∩ No1 = Fintype.piFinset (fun _ : Fin ℓ =>
          ((Finset.univ : Finset (Fin ℓ)).erase ⟨0, by omega⟩).erase ⟨1, by omega⟩) := by
        ext f; simp [No0, No1, Fintype.mem_piFinset, Fin.ext_iff]
        exact ⟨fun ⟨h0, h1⟩ i => ⟨h1 i, h0 i⟩, fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩⟩
      rw [hEq, Fintype.card_piFinset]
      have h10 : (⟨1, by omega⟩ : Fin ℓ) ∈ (Finset.univ : Finset (Fin ℓ)).erase ⟨0, by omega⟩ :=
        mem_erase.mpr ⟨by simp [Fin.ext_iff], mem_univ _⟩
      simp [card_erase_of_mem h10, card_erase_of_mem (mem_univ _), prod_const, Nat.sub_sub]
    have hcompl : GoodF = Finset.univ \ (No0 ∪ No1) := by
      ext f; simp only [GoodF, No0, No1, Finset.mem_sdiff, mem_union, mem_filter, mem_univ, true_and]
      push Not; rfl
    have hU := card_union_add_card_inter No0 No1
    have hsdiff := card_sdiff_add_card_eq_card (subset_univ (No0 ∪ No1))
    rw [← hcompl] at hsdiff
    simp only [card_univ, Fintype.card_pi, Fintype.card_fin, prod_const] at hsdiff
    unfold N2; omega
  let nextIdx (j : Fin ℓ) : Fin ℓ := ⟨(j.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hnext_ne : ∀ j : Fin ℓ, nextIdx j ≠ j := by
    intro j heq; have h := congrArg Fin.val heq; dsimp [nextIdx] at h
    by_cases hlt : j.val + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · rw [show j.val + 1 = ℓ by omega, Nat.mod_self] at h; omega
  have hsub_card : ∀ j : Fin ℓ, Fintype.card { i : Fin ℓ // i ≠ j ∧ i ≠ nextIdx j } = ℓ - 2 := by
    intro j
    have heq : Fintype.card { i : Fin ℓ // i ≠ j ∧ i ≠ nextIdx j } =
        ((Finset.univ.erase j).erase (nextIdx j)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x => ⟨x.1, mem_erase.mpr ⟨x.2.2, mem_erase.mpr ⟨x.2.1, mem_univ _⟩⟩⟩,
         fun x => ⟨x.1, (mem_erase.mp (mem_erase.mp x.2).2).1, (mem_erase.mp x.2).1⟩,
         fun _ => rfl, fun _ => rfl⟩
    rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hnext_ne j, mem_univ _⟩),
        card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    omega
  let witSet (j : Fin ℓ) (g : { i : Fin ℓ // i ≠ j ∧ i ≠ nextIdx j } → Fin (ℓ - 2)) : Finset ℕ :=
    {j.val * ℓ, j.val * ℓ + 1} ∪
      Finset.univ.image (fun i : { i : Fin ℓ // i ≠ j ∧ i ≠ nextIdx j } => i.1.val * ℓ + ((g i).val + 2))
  let C₂ : Finset (Finset ℕ) :=
    (Finset.univ : Finset (Fin ℓ)).biUnion (fun j => Finset.univ.image (witSet j))
  have hC2_card : C₂.card ≤ ℓ * (ℓ - 2) ^ (ℓ - 2) := by
    calc C₂.card ≤ ∑ j : Fin ℓ, (Finset.univ.image (witSet j)).card := card_biUnion_le
      _ ≤ ∑ j : Fin ℓ, (Finset.univ : Finset ({ i : Fin ℓ // i ≠ j ∧ i ≠ nextIdx j } → Fin (ℓ - 2))).card :=
          sum_le_sum (fun _ _ => card_image_le)
      _ = ∑ _j : Fin ℓ, (ℓ - 2) ^ (ℓ - 2) := by
          refine sum_congr rfl (fun j _ => ?_)
          rw [card_univ, Fintype.card_pi]; simp [Fintype.card_fin, prod_const, hsub_card j]
      _ = ℓ * (ℓ - 2) ^ (ℓ - 2) := by simp
  let C : Finset (Finset ℕ) := C₁ ∪ C₂
  have hC_card : C.card ≤ U2 ℓ := by
    unfold U2
    calc C.card ≤ C₁.card + C₂.card := card_union_le C₁ C₂
      _ ≤ GoodF.card + ℓ * (ℓ - 2) ^ (ℓ - 2) := Nat.add_le_add card_image_le hC2_card
      _ = N2 ℓ + ℓ * (ℓ - 2) ^ (ℓ - 2) := by rw [hGoodF_card]
  have hC_mem_card : ∀ S ∈ C, S.card = ℓ := by
    intro S hS; rcases mem_union.mp hS with h1 | h2
    · obtain ⟨f, _, rfl⟩ := mem_image.mp h1
      rw [card_image_of_injective]
      · simp
      · intro i₁ i₂ heq
        exact Fin.ext (eq_of_mul_add_eq heq (f i₁).isLt (f i₂).isLt)
    · obtain ⟨j, _, hj⟩ := mem_biUnion.mp h2
      obtain ⟨g, _, rfl⟩ := mem_image.mp hj
      have hdisj : Disjoint ({j.val * ℓ, j.val * ℓ + 1} : Finset ℕ)
          (Finset.univ.image (fun i : { i : Fin ℓ // i ≠ j ∧ i ≠ nextIdx j } => i.1.val * ℓ + ((g i).val + 2))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx2
        have hlt : (g i).val + 2 < ℓ := by have := (g i).isLt; omega
        simp only [mem_insert, mem_singleton] at hx1
        rcases hx1 with heq | heq
        · exact i.2.1 (Fin.ext (eq_of_mul_add_eq (by simpa using heq) hlt (by omega : 0 < ℓ)))
        · exact i.2.1 (Fin.ext (eq_of_mul_add_eq heq hlt (by omega : 1 < ℓ)))
      have hinj : Function.Injective (fun i : { i : Fin ℓ // i ≠ j ∧ i ≠ nextIdx j } =>
          i.1.val * ℓ + ((g i).val + 2)) := by
        intro i₁ i₂ heq
        have hlt1 : (g i₁).val + 2 < ℓ := by have := (g i₁).isLt; omega
        have hlt2 : (g i₂).val + 2 < ℓ := by have := (g i₂).isLt; omega
        exact Subtype.ext (Fin.ext (eq_of_mul_add_eq heq hlt1 hlt2))
      rw [card_union_of_disjoint hdisj, card_pair (by omega), card_image_of_injective _ hinj,
          card_univ, hsub_card j]
      omega
  have hC_ne : C.Nonempty := by
    let f0 : Fin ℓ → Fin ℓ := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    have hf0 : f0 ∈ GoodF := by
      simp only [GoodF, mem_filter, mem_univ, true_and]
      exact ⟨⟨⟨0, by omega⟩, by simp [f0]⟩, ⟨⟨1, by omega⟩, by simp [f0]⟩⟩
    exact ⟨transSet f0, mem_union_left _ (mem_image.mpr ⟨f0, hf0, rfl⟩)⟩
  obtain ⟨S₀, hS₀⟩ := hC_ne
  let eC : Fin C.card ≃ { S : Finset ℕ // S ∈ C } := (Fintype.equivFinOfCardEq (by simp)).symm
  let L_N : Fin (U2 ℓ) → Finset ℕ := fun idx =>
    if h : idx.val < C.card then (eC ⟨idx.val, h⟩).1 else S₀
  have hLN : ∀ idx : Fin (U2 ℓ), (L_N idx).card = ℓ := by
    intro idx; simp only [L_N]; split_ifs with h
    · exact hC_mem_card _ (eC ⟨idx.val, h⟩).2
    · exact hC_mem_card _ hS₀
  obtain ⟨c_M, c_N, hcM, hcN, hproper⟩ := hch (canonicalB2 ℓ) L_N (canonicalB2_uniform ℓ hℓ) hLN
  let T : Finset ℕ := Finset.univ.image c_M
  have hcover : ∃ S ∈ C, S ⊆ T := by
    have hblk : ∀ i : Fin ℓ, ∃ y : Fin ℓ, c_M ⟨i.val, by omega⟩ = i.val * ℓ + y.val := by
      intro i; have hm := hcM ⟨i.val, by omega⟩
      simp only [canonicalB2, i.isLt, ↓reduceIte, mem_image, mem_range] at hm
      obtain ⟨y, hy, heq⟩ := hm; exact ⟨⟨y, hy⟩, heq.symm⟩
    choose f hf using hblk
    have hA_c : ∃ iA : Fin ℓ, c_M ⟨ℓ, by omega⟩ = iA.val * ℓ := by
      have hm := hcM ⟨ℓ, by omega⟩
      simp only [canonicalB2, lt_irrefl, ↓reduceIte, mem_image, mem_range] at hm
      obtain ⟨i, hi, heq⟩ := hm; exact ⟨⟨i, hi⟩, heq.symm⟩
    have hD_c : ∃ iD : Fin ℓ, c_M ⟨ℓ + 1, by omega⟩ = iD.val * ℓ + 1 := by
      have hm := hcM ⟨ℓ + 1, by omega⟩
      simp only [canonicalB2, show ¬ (ℓ + 1 < ℓ) by omega, show ¬ (ℓ + 1 = ℓ) by omega,
        ↓reduceIte, mem_image, mem_range] at hm
      obtain ⟨i, hi, heq⟩ := hm; exact ⟨⟨i, hi⟩, heq.symm⟩
    obtain ⟨iA, hiA⟩ := hA_c; obtain ⟨iD, hiD⟩ := hD_c
    have hfinT : ∀ i : Fin ℓ, i.val * ℓ + (f i).val ∈ T := fun i =>
      mem_image.mpr ⟨⟨i.val, by omega⟩, mem_univ _, hf i⟩
    have hiA_T : iA.val * ℓ ∈ T := mem_image.mpr ⟨⟨ℓ, by omega⟩, mem_univ _, hiA⟩
    have hiD_T : iD.val * ℓ + 1 ∈ T := mem_image.mpr ⟨⟨ℓ + 1, by omega⟩, mem_univ _, hiD⟩
    have hwit_of : ∀ (j : Fin ℓ), j.val * ℓ ∈ T → j.val * ℓ + 1 ∈ T →
        (∀ i : Fin ℓ, i ≠ j → 2 ≤ (f i).val) → ∃ S ∈ C, S ⊆ T := by
      intro j hj0 hj1 hall2
      let g : { i : Fin ℓ // i ≠ j ∧ i ≠ nextIdx j } → Fin (ℓ - 2) :=
        fun i => ⟨(f i.1).val - 2, by have := (f i.1).isLt; have := hall2 i.1 i.2.1; omega⟩
      refine ⟨witSet j g, mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_image.mpr ⟨g, mem_univ _, rfl⟩⟩), ?_⟩
      intro x hx; rcases mem_union.mp hx with hx2 | hximg
      · simp only [mem_insert, mem_singleton] at hx2
        rcases hx2 with rfl | rfl; exact hj0; exact hj1
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hximg
        have hge2 := hall2 i.1 i.2.1
        have heq : i.1.val * ℓ + ((g i).val + 2) = i.1.val * ℓ + (f i.1).val := by simp only [g]; omega
        rw [heq]; exact hfinT i.1
    by_cases hhas0 : ∃ i : Fin ℓ, (f i).val = 0
    · by_cases hhas1 : ∃ j : Fin ℓ, (f j).val = 1
      · refine ⟨transSet f, mem_union_left _ (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hhas0, hhas1⟩, rfl⟩), ?_⟩
        intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hfinT i
      · push Not at hhas1
        by_cases hother0 : ∃ i : Fin ℓ, i ≠ iD ∧ (f i).val = 0
        · obtain ⟨i0, hi0ne, hi0⟩ := hother0
          let f' : Fin ℓ → Fin ℓ := fun k => if k = iD then ⟨1, by omega⟩ else f k
          refine ⟨transSet f', mem_union_left _ (mem_image.mpr ⟨f', mem_filter.mpr ⟨mem_univ _,
            ⟨i0, by simp [f', hi0ne, hi0]⟩, ⟨iD, by simp [f']⟩⟩, rfl⟩), ?_⟩
          intro x hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx
          simp only [f']
          split_ifs with hk
          · subst hk; exact hiD_T
          · exact hfinT k
        · push Not at hother0; obtain ⟨i0, hi0⟩ := hhas0
          have hi0eq : i0 = iD := by by_contra hne; exact hother0 i0 hne hi0
          subst hi0eq
          exact hwit_of i0 (by have := hfinT i0; simpa [hi0] using this) hiD_T
            (fun i hi => by have := hother0 i hi; have := hhas1 i; omega)
    · push Not at hhas0
      by_cases hhas1 : ∃ j : Fin ℓ, (f j).val = 1
      · by_cases hother1 : ∃ j : Fin ℓ, j ≠ iA ∧ (f j).val = 1
        · obtain ⟨j1, hj1ne, hj1⟩ := hother1
          let f' : Fin ℓ → Fin ℓ := fun k => if k = iA then ⟨0, by omega⟩ else f k
          refine ⟨transSet f', mem_union_left _ (mem_image.mpr ⟨f', mem_filter.mpr ⟨mem_univ _,
            ⟨iA, by simp [f']⟩, ⟨j1, by simp [f', hj1ne, hj1]⟩⟩, rfl⟩), ?_⟩
          intro x hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx
          simp only [f']
          split_ifs with hk
          · subst hk; simpa using hiA_T
          · exact hfinT k
        · push Not at hother1; obtain ⟨j1, hj1⟩ := hhas1
          have hj1eq : j1 = iA := by by_contra hne; exact hother1 j1 hne hj1
          subst hj1eq
          exact hwit_of j1 hiA_T (by have := hfinT j1; simpa [hj1] using this)
            (fun i hi => by have := hother1 i hi; have := hhas0 i; omega)
      · push Not at hhas1
        by_cases hAD : iA = iD
        · subst hAD
          exact hwit_of iA hiA_T hiD_T (fun i _ => by have := hhas0 i; have := hhas1 i; omega)
        · let f' : Fin ℓ → Fin ℓ := fun k =>
            if k = iA then ⟨0, by omega⟩ else if k = iD then ⟨1, by omega⟩ else f k
          refine ⟨transSet f', mem_union_left _ (mem_image.mpr ⟨f', mem_filter.mpr ⟨mem_univ _,
            ⟨iA, by simp [f']⟩, ⟨iD, by simp [f', Ne.symm hAD]⟩⟩, rfl⟩), ?_⟩
          intro x hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx
          simp only [f']; split_ifs with h1 h2
          · subst h1; simpa using hiA_T
          · subst h2; exact hiD_T
          · exact hfinT k
  obtain ⟨S, hSC, hST⟩ := hcover
  let idxC : Fin C.card := eC.symm ⟨S, hSC⟩
  let idx : Fin (U2 ℓ) := ⟨idxC.val, lt_of_lt_of_le idxC.isLt hC_card⟩
  have hLN_eq : L_N idx = S := by
    simp only [L_N, idx, idxC.isLt, ↓reduceDIte]
    exact congrArg Subtype.val (eC.apply_symm_apply ⟨S, hSC⟩)
  obtain ⟨i, _, hi⟩ := mem_image.mp (hST (hLN_eq ▸ hcN idx))
  exact hproper i idx hi

theorem choiceThreshold_two_le_U2 (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : choiceThreshold 2 ℓ ≤ U2 ℓ := by
  have hU2_pos : 1 ≤ U2 ℓ := by
    have hpow := two_mul_pred_pow_le ℓ (by omega)
    have h1 : 1 ≤ (ℓ - 2) ^ (ℓ - 2) := Nat.one_le_pow _ _ (by omega)
    unfold U2 N2; nlinarith
  exact Nat.sInf_le ⟨hU2_pos, canonicalB2_nonchoosable_U2 ℓ hℓ⟩

/-- **Master Squeeze-Limit Combiner:** Once `pConst^2 ≤ hittingWeight s A` is proved for all
    nonempty `s`-uniform families of deficit `≤ 2`, this immediately yields `Gamma 2 = pConst^2`
    and the complete `ChoiceThresholdLimitK2Statement`. -/
theorem gamma2_and_limit_of_deficit2_bound
    (hbound : ∀ {s r : ℕ} (A : Fin r → Finset ℕ),
      1 ≤ s → 1 ≤ r → IsUniform s A → deficit A ≤ 2 → pConst ^ 2 ≤ hittingWeight s A) :
    Gamma 2 = pConst ^ 2 ∧ ChoiceThresholdLimitK2Statement := by
  have hlb_t2 : ∀ ℓ : ℕ, 1 ≤ ℓ → pConst ^ 2 * (ℓ : ℝ) ^ ℓ ≤ (choiceThreshold 2 ℓ : ℝ) := by
    intro ℓ hℓ
    have hmem := Nat.sInf_mem (s := { n : ℕ | 1 ≤ n ∧ ¬ IsChoosableBipartite (ℓ + 2) n ℓ })
      ⟨ℓ ^ ℓ, Nat.one_le_pow ℓ ℓ (by omega), ert_nonchoosable 2 ℓ hℓ⟩
    obtain ⟨L_M, hLM, hdef, hWle⟩ := bipartite_nonchoosable_lower_bound hℓ hmem.2
    have hWp : pConst ^ 2 ≤ hittingWeight ℓ L_M := hbound L_M hℓ (by omega) hLM hdef
    have hpow_nn : (0 : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by positivity
    calc pConst ^ 2 * (ℓ : ℝ) ^ ℓ = (ℓ : ℝ) ^ ℓ * pConst ^ 2 := mul_comm _ _
      _ ≤ (ℓ : ℝ) ^ ℓ * hittingWeight ℓ L_M := mul_le_mul_of_nonneg_left hWp hpow_nn
      _ ≤ (choiceThreshold 2 ℓ : ℝ) := hWle
  have hlb_ratio : ∀ ℓ : ℕ, 1 ≤ ℓ → pConst ^ 2 ≤ (choiceThreshold 2 ℓ : ℝ) / (ℓ : ℝ) ^ ℓ := by
    intro ℓ hℓ
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ ℓ := by positivity
    rw [le_div_iff₀ hpos]; exact hlb_t2 ℓ hℓ
  have htend : Tendsto (fun ℓ : ℕ => (choiceThreshold 2 ℓ : ℝ) / (ℓ : ℝ) ^ ℓ)
      atTop (nhds (pConst ^ 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_U2_div_pow ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ; exact hlb_ratio ℓ hℓ
    · filter_upwards [eventually_ge_atTop 3] with ℓ hℓ
      have hpos : (0 : ℝ) < (ℓ : ℝ) ^ ℓ := by positivity
      exact div_le_div_of_nonneg_right (by exact_mod_cast choiceThreshold_two_le_U2 ℓ hℓ) hpos.le
  have hGamma_eq : Gamma 2 = pConst ^ 2 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp tendsto_U2_div_pow) ε hε
      let ℓ := max N 3
      have hℓ3 : 3 ≤ ℓ := le_max_right _ _
      have hmem := Nat.sInf_mem (s := { n : ℕ | 1 ≤ n ∧ ¬ IsChoosableBipartite (ℓ + 2) n ℓ })
        ⟨ℓ ^ ℓ, Nat.one_le_pow ℓ ℓ (by omega), ert_nonchoosable 2 ℓ (by omega)⟩
      obtain ⟨L_M, hLM, hdef, hWle⟩ := bipartite_nonchoosable_lower_bound (by omega) hmem.2
      have hW_mem : hittingWeight ℓ L_M ∈ uniformWeightsSet 2 :=
        ⟨ℓ, ℓ + 2, L_M, by omega, by omega, hLM, hdef, rfl⟩
      have hbdd : BddBelow (uniformWeightsSet 2) :=
        ⟨pConst ^ 2, by rintro w ⟨s, r, A, hs, hr, hU, hd, rfl⟩; exact hbound A hs hr hU hd⟩
      have hG_le : Gamma 2 ≤ hittingWeight ℓ L_M := csInf_le hbdd hW_mem
      have hpos : (0 : ℝ) < (ℓ : ℝ) ^ ℓ := by positivity
      have hW_ratio : hittingWeight ℓ L_M ≤ (U2 ℓ : ℝ) / (ℓ : ℝ) ^ ℓ := by
        change (ℓ : ℝ) ^ ℓ * hittingWeight ℓ L_M ≤ (choiceThreshold 2 ℓ : ℝ) at hWle
        calc hittingWeight ℓ L_M ≤ (choiceThreshold 2 ℓ : ℝ) / (ℓ : ℝ) ^ ℓ := by
              rw [le_div_iff₀ hpos]; linarith
          _ ≤ (U2 ℓ : ℝ) / (ℓ : ℝ) ^ ℓ :=
              div_le_div_of_nonneg_right (by exact_mod_cast choiceThreshold_two_le_U2 ℓ hℓ3) hpos.le
      have hdist := hN ℓ (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    · refine le_csInf ?_ ?_
      · exact ⟨hittingWeight 3 (canonicalB2 3), 3, 5, canonicalB2 3, by omega, by omega,
          canonicalB2_uniform 3 (by omega), by rw [canonicalB2_deficit 3 (by omega)], rfl⟩
      · rintro w ⟨s, r, A, hs, hr, hU, hd, rfl⟩; exact hbound A hs hr hU hd
  have hiInf_eq : (⨅ ℓ : { ℓ : ℕ // 1 ≤ ℓ }, (choiceThreshold 2 ℓ.1 : ℝ) / (ℓ.1 : ℝ) ^ ℓ.1) = pConst ^ 2 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      let ℓ := max N 1
      have hbdd : BddBelow (Set.range fun x : { ℓ : ℕ // 1 ≤ ℓ } =>
          (choiceThreshold 2 x.1 : ℝ) / (x.1 : ℝ) ^ x.1) :=
        ⟨pConst ^ 2, by rintro _ ⟨x, rfl⟩; exact hlb_ratio x.1 x.2⟩
      have hle : (⨅ x : { ℓ : ℕ // 1 ≤ ℓ }, (choiceThreshold 2 x.1 : ℝ) / (x.1 : ℝ) ^ x.1) ≤
          (choiceThreshold 2 ℓ : ℝ) / (ℓ : ℝ) ^ ℓ :=
        ciInf_le hbdd ⟨ℓ, le_max_right _ _⟩
      have hdist := hN ℓ (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    · exact le_ciInf (fun x => hlb_ratio x.1 x.2)
  exact ⟨hGamma_eq, htend, hiInf_eq, hlb_t2⟩

end ThresholdBounds

end BipartiteChoice
