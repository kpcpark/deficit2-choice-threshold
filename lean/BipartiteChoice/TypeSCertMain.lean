import BipartiteChoice.TypeSCert2
import BipartiteChoice.TypeSCert3
import BipartiteChoice.TypeSCert4
import BipartiteChoice.TypeSCert5
import BipartiteChoice.TypeSCert6
import BipartiteChoice.TypeSCert7
import BipartiteChoice.TypeSCert8

/-!
# BipartiteChoice — Module 4a Main: Exact Type `S` L1-Slack Proof `F_univ ≥ 2/5` (`BipartiteChoice/TypeSCertMain.lean`)

Merges the 7 kernel-verified `S_5`-orbit canonical polynomials from `TypeSCert2`..`TypeSCert8` against
`certS_fOrb` (`TypeSCertEngine`), verifies the exact integer L1-slack inequality
`c0_rem - neg_L1 = 948450876882200 ≥ 0` over the `298` canonical orbits (`0` `sorry`,
`0` `native_decide`), proves `avgOrbitBPoly certS_fCompactB v = 120 * (FUnivReal v - 2/5)`
via pure `S_5` orbit-averaging symmetry, and concludes **`theorem F_univ_ge_two_fifths`**.
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Exact Real Domain `TypeSValid` & `S_5`-Equivariance of `sVal` and `qVal` -/

section RealDomain

/-- Singleton slack `s_i = 1 - m_i - ∑_{j ≠ i} x_{ij}` at `v : ℕ → ℝ`. -/
def sVal (v : ℕ → ℝ) (i : Fin 5) : ℝ :=
  1 - v i.val - ∑ j ∈ Finset.univ.erase i, v (edgeVar i.val j.val)

/-- Triple-sum slack `q_i = ∑_j m_j - 3 m_i` at `v : ℕ → ℝ`. -/
def qVal (v : ℕ → ℝ) (i : Fin 5) : ℝ :=
  (∑ j : Fin 5, v j.val) - 3 * v i.val

/-- Valid Type `S` coordinate tuple `v : ℕ → ℝ` (`[0, 1]` bounds, `s_i ≥ 0`, `q_i ≥ 0`). -/
structure TypeSValid (v : ℕ → ℝ) : Prop where
  hv0 : ∀ k, 0 ≤ v k
  hv1 : ∀ k, v k ≤ 1
  hS  : ∀ i : Fin 5, 0 ≤ sVal v i
  hQ  : ∀ i : Fin 5, 0 ≤ qVal v i

lemma edgeVar_comm (a b : ℕ) : edgeVar a b = edgeVar b a := by
  unfold edgeVar; rw [min_comm, max_comm]

lemma permVars_vert (σ : Equiv.Perm (Fin 5)) (v : ℕ → ℝ) (i : Fin 5) :
    permVars σ v i.val = v (σ i).val := by
  fin_cases i <;> rfl

lemma permVars_edge (σ : Equiv.Perm (Fin 5)) (v : ℕ → ℝ) {i j : Fin 5} (hij : i ≠ j) :
    permVars σ v (edgeVar i.val j.val) = v (edgeVar (σ i).val (σ j).val) := by
  unfold permVars permIdx5
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp only [edgeVar, varMap5]; rfl)
    | (simp only [edgeVar, varMap5]; congr 1; exact edgeVar_comm _ _)

lemma sVal_permVars (σ : Equiv.Perm (Fin 5)) (v : ℕ → ℝ) (i : Fin 5) :
    sVal (permVars σ v) i = sVal v (σ i) := by
  unfold sVal; rw [permVars_vert]
  congr 1
  refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
  · intro j hj; exact mem_erase.mpr ⟨σ.injective.ne (mem_erase.mp hj).1, mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro k hk
    refine ⟨σ.symm k, mem_erase.mpr ⟨fun h => (mem_erase.mp hk).1 (by rw [← h, σ.apply_symm_apply]), mem_univ _⟩,
      σ.apply_symm_apply k⟩
  · intro j hj; exact permVars_edge σ v (mem_erase.mp hj).1.symm

lemma qVal_permVars (σ : Equiv.Perm (Fin 5)) (v : ℕ → ℝ) (i : Fin 5) :
    qVal (permVars σ v) i = qVal v (σ i) := by
  unfold qVal; rw [permVars_vert]
  have hsum : ∑ j : Fin 5, permVars σ v j.val = ∑ j : Fin 5, v j.val := by
    simp_rw [permVars_vert]
    exact Equiv.sum_comp σ (fun k : Fin 5 => v k.val)
  rw [hsum]

lemma TypeSValid_permVars (σ : Equiv.Perm (Fin 5)) {v : ℕ → ℝ} (hv : TypeSValid v) :
    TypeSValid (permVars σ v) where
  hv0 k := hv.hv0 _
  hv1 k := hv.hv1 _
  hS i := by rw [sVal_permVars]; exact hv.hS (σ i)
  hQ i := by rw [qVal_permVars]; exact hv.hQ (σ i)

lemma evalPoly_cS0 (v : ℕ → ℝ) : evalPoly v cS0 = sVal v 0 := by
  simp [cS0, sVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five, edgeVar]; ring
lemma evalPoly_cS1 (v : ℕ → ℝ) : evalPoly v cS1 = sVal v 1 := by
  simp [cS1, sVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five, edgeVar]; ring
lemma evalPoly_cS2 (v : ℕ → ℝ) : evalPoly v cS2 = sVal v 2 := by
  simp [cS2, sVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five, edgeVar]; ring
lemma evalPoly_cS3 (v : ℕ → ℝ) : evalPoly v cS3 = sVal v 3 := by
  simp [cS3, sVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five, edgeVar]; ring
lemma evalPoly_cS4 (v : ℕ → ℝ) : evalPoly v cS4 = sVal v 4 := by
  simp [cS4, sVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five, edgeVar]; ring

lemma evalPoly_cQ0 (v : ℕ → ℝ) : evalPoly v cQ0 = qVal v 0 := by
  simp [cQ0, qVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five]; ring
lemma evalPoly_cQ1 (v : ℕ → ℝ) : evalPoly v cQ1 = qVal v 1 := by
  simp [cQ1, qVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five]; ring
lemma evalPoly_cQ2 (v : ℕ → ℝ) : evalPoly v cQ2 = qVal v 2 := by
  simp [cQ2, qVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five]; ring
lemma evalPoly_cQ3 (v : ℕ → ℝ) : evalPoly v cQ3 = qVal v 3 := by
  simp [cQ3, qVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five]; ring
lemma evalPoly_cQ4 (v : ℕ → ℝ) : evalPoly v cQ4 = qVal v 4 := by
  simp [cQ4, qVal, evalPoly, evalMonom, evalMonomAux, Fin.sum_univ_five]; ring

end RealDomain

/-! ### 2. Combining All 46 `g`-Groups & Exact Integer L1-Slack Check -/

section L1SlackMerge

def certS_sosOrb : SPoly :=
  mergeAllF 4 [
    certS_s0_q1Orb, certS_s0_q2Orb, certS_s0_q3Orb, certS_s0_q4Orb,
    certS_nos0_aOrb, certS_nos0_bOrb, certS_nos0_cOrb]

def certS_diffOrb : SPoly :=
  mergeAddF (scalePoly (2 * 10 ^ 14) certS_fOrb) (scalePoly (-3) certS_sosOrb)

set_option maxRecDepth 10000 in
/-- Exact integer L1-slack identity on the `298` canonical `S_5` orbits (pure kernel `decide`):
    `c0_rem - neg_L1 = 948450876882200`. -/
theorem certS_l1_slack_exact :
    constCoeff certS_diffOrb - negL1Rest certS_diffOrb = 948450876882200 := by
  decide

theorem certS_l1_slack_nonneg : 0 ≤ constCoeff certS_diffOrb - negL1Rest certS_diffOrb := by
  rw [certS_l1_slack_exact]; omega

lemma avgOrbitPoly_scalePoly (c : ℤ) (p : SPoly) (v : ℕ → ℝ) :
    avgOrbitPoly (scalePoly c p) v = (c : ℝ) * avgOrbitPoly p v := by
  unfold avgOrbitPoly
  simp only [evalPoly_scalePoly, ← Finset.mul_sum]; ring

lemma avgOrbitPoly_certS_sosOrb_nonneg {v : ℕ → ℝ} (hv : TypeSValid v) :
    0 ≤ avgOrbitPoly certS_sosOrb v := by
  have hs0_nbf : ∀ τ : Equiv.Perm (Fin 5), NonnegBPolyF (permVars τ v) 5 certS_s0B := fun τ => by
    have hτ := TypeSValid_permVars τ hv
    exact certS_s0B_nbf hτ.hv0
      (by rw [evalPoly_cS0]; exact hτ.hS 0) (by rw [evalPoly_cS1]; exact hτ.hS 1)
      (by rw [evalPoly_cS2]; exact hτ.hS 2) (by rw [evalPoly_cQ0]; exact hτ.hQ 0)
      (by rw [evalPoly_cQ1]; exact hτ.hQ 1) (by rw [evalPoly_cQ2]; exact hτ.hQ 2)
      (by rw [evalPoly_cQ3]; exact hτ.hQ 3)
  have hna_nbf : ∀ τ : Equiv.Perm (Fin 5), NonnegBPolyF (permVars τ v) 5 certS_nos0_aB := fun τ => by
    have hτ := TypeSValid_permVars τ hv
    exact certS_nos0_aB_nbf hτ.hv0
      (by rw [evalPoly_cQ0]; exact hτ.hQ 0) (by rw [evalPoly_cQ1]; exact hτ.hQ 1)
      (by rw [evalPoly_cQ2]; exact hτ.hQ 2)
  have hnb_nbf : ∀ τ : Equiv.Perm (Fin 5), NonnegBPolyF (permVars τ v) 5 certS_nos0_bB := fun τ => by
    have hτ := TypeSValid_permVars τ hv
    exact certS_nos0_bB_nbf hτ.hv0
      (by rw [evalPoly_cQ0]; exact hτ.hQ 0) (by rw [evalPoly_cQ1]; exact hτ.hQ 1)
      (by rw [evalPoly_cQ2]; exact hτ.hQ 2) (by rw [evalPoly_cQ3]; exact hτ.hQ 3)
      (by rw [evalPoly_cQ4]; exact hτ.hQ 4)
  have hnc_nbf : ∀ τ : Equiv.Perm (Fin 5), NonnegBPolyF (permVars τ v) 5 certS_nos0_cB := fun τ => by
    have hτ := TypeSValid_permVars τ hv
    exact certS_nos0_cB_nbf hτ.hv0
      (by rw [evalPoly_cQ0]; exact hτ.hQ 0) (by rw [evalPoly_cQ1]; exact hτ.hQ 1)
      (by rw [evalPoly_cQ2]; exact hτ.hQ 2) (by rw [evalPoly_cQ3]; exact hτ.hQ 3)
  unfold certS_sosOrb
  rw [avgOrbitPoly_mergeAllF]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hb_s0 := (hs0_nbf 1).1
  rw [avgOrbitPoly_s0_q1 v hb_s0, avgOrbitPoly_s0_q2 v hb_s0,
      avgOrbitPoly_s0_q3 v hb_s0, avgOrbitPoly_s0_q4 v hb_s0,
      avgOrbitPoly_nos0_a v (hna_nbf 1).1, avgOrbitPoly_nos0_b v (hnb_nbf 1).1,
      avgOrbitPoly_nos0_c v (hnc_nbf 1).1]
  have hs0_sum : avgOrbitBPoly (certS_s0B.take 15) v +
      (avgOrbitBPoly ((certS_s0B.drop 15).take 15) v +
       (avgOrbitBPoly ((certS_s0B.drop 30).take 15) v + avgOrbitBPoly (certS_s0B.drop 45) v)) =
      avgOrbitBPoly certS_s0B v := by
    rw [avgOrbitBPoly_split4 certS_s0B v]; ring
  have h0 := avgOrbitBPoly_nonneg_of_nbf hs0_nbf
  have ha := avgOrbitBPoly_nonneg_of_nbf hna_nbf
  have hb := avgOrbitBPoly_nonneg_of_nbf hnb_nbf
  have hc := avgOrbitBPoly_nonneg_of_nbf hnc_nbf
  linarith

lemma avgOrbitBPoly_certS_fCompactB_margin {v : ℕ → ℝ} (hv : TypeSValid v) :
    (948450876882200:ℝ) ≤ (2*10^14)*avgOrbitBPoly certS_fCompactB v := by
  have hge := avgOrbitPoly_ge_l1_slack hv.hv0 hv.hv1 certS_diffOrb
  rw [certS_l1_slack_exact] at hge
  unfold certS_diffOrb at hge
  rw [avgOrbitPoly_mergeAddF, avgOrbitPoly_scalePoly, avgOrbitPoly_scalePoly, avgOrbitPoly_certS_fOrb] at hge
  have hsos := avgOrbitPoly_certS_sosOrb_nonneg hv
  push_cast at hge
  linarith

lemma avgOrbitBPoly_certS_fCompactB_nonneg {v : ℕ → ℝ} (hv : TypeSValid v) :
    0 ≤ avgOrbitBPoly certS_fCompactB v := by
  have h := avgOrbitBPoly_certS_fCompactB_margin hv
  linarith

end L1SlackMerge

/-! ### 3. `S_5` Orbit-Averaging Collapse & Main Theorem `F_univ_ge_two_fifths` -/

section FUnivMain

/-- Real `S_5`-orbit average of an arbitrary functional `f : (ℕ → ℝ) → ℝ`. -/
noncomputable def avgFn (f : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ) : ℝ :=
  (1 / 120 : ℝ) * ∑ τ : Equiv.Perm (Fin 5), f (permVars τ v)

lemma avgFn_comp (σ : Equiv.Perm (Fin 5)) (f : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ) :
    avgFn (fun u => f (permVars σ u)) v = avgFn f v := by
  unfold avgFn; apply congrArg ((1 / 120 : ℝ) * ·)
  have hterm : ∀ τ : Equiv.Perm (Fin 5), permVars σ (permVars τ v) = permVars (τ * σ) v := by
    intro τ; funext k; simp [permVars, permIdx5_comp]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => f (permVars τ v))

lemma avgFn_add (f g : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ) :
    avgFn (fun u => f u + g u) v = avgFn f v + avgFn g v := by
  unfold avgFn; rw [Finset.sum_add_distrib]; ring

lemma avgFn_sub (f g : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ) :
    avgFn (fun u => f u - g u) v = avgFn f v - avgFn g v := by
  unfold avgFn; rw [Finset.sum_sub_distrib]; ring

lemma avgFn_const_mul (c : ℝ) (f : (ℕ → ℝ) → ℝ) (v : ℕ → ℝ) :
    avgFn (fun u => c * f u) v = c * avgFn f v := by
  unfold avgFn; rw [← Finset.mul_sum]; ring

lemma avgFn_const (c : ℝ) (v : ℕ → ℝ) : avgFn (fun _ => c) v = c := by
  unfold avgFn
  have hcard : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) = 120 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  simp [hcard]

private lemma card_perm_at_zero (i : Fin 5) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = i)).card = 24 := by
  have heq : ∀ j : Fin 5, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = j)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = 0)).card := fun j => by
    refine Finset.card_bij (fun σ _ => Equiv.swap 0 j * σ) ?_ ?_ ?_
    · intro σ hσ; simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hσ ⊢
      rw [hσ, Equiv.swap_apply_right]
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro τ hτ; refine ⟨Equiv.swap 0 j * τ, ?_, by simp [← mul_assoc]⟩
      simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hτ ⊢
      rw [hτ, Equiv.swap_apply_left]
  have htot : ∑ j : Fin 5, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = j)).card = 120 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin 5) => σ 0)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => mem_univ _)
    have h120 : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  simp_rw [heq] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
  rw [heq i]; omega

private lemma sum_perm_at_zero (g : Fin 5 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 5), g (σ 0) = 24 * ∑ i : Fin 5, g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin 5) => σ 0) (fun _ _ => mem_univ _)]
  have hfib : ∀ i : Fin 5,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = i), g (σ 0) = 24 * g i := fun i => by
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(mem_filter.mp hσ).2])]
    rw [Finset.sum_const, card_perm_at_zero i, nsmul_eq_mul]; norm_num
  simp_rw [hfib, ← Finset.mul_sum]

private lemma card_perm_at_zero_one {i j : Fin 5} (hij : i ≠ j) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = i ∧ σ 1 = j)).card = 6 := by
  let P2 := Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2)
  have heq : ∀ p ∈ P2,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1) = p)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1) = (0, 1))).card := by
    rintro ⟨a, b⟩ hp
    have hab : a ≠ b := (mem_filter.mp hp).2
    let τ1 : Equiv.Perm (Fin 5) := Equiv.swap 0 a
    let τ : Equiv.Perm (Fin 5) := Equiv.swap (τ1 1) b * τ1
    have hτ0 : τ 0 = a := by
      have ha1 : τ1 0 = a := Equiv.swap_apply_left 0 a
      have hne : τ1 1 ≠ a := by rw [← ha1]; exact τ1.injective.ne (by decide)
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, ha1]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm hab
    have hτ1 : τ 1 = b := by
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
    refine Finset.card_bij (fun σ _ => τ.symm * σ) ?_ ?_ ?_
    · intro σ hσ; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, Equiv.Perm.coe_mul,
        Function.comp_apply] at hσ ⊢
      exact ⟨by rw [hσ.1, ← hτ0, τ.symm_apply_apply], by rw [hσ.2, ← hτ1, τ.symm_apply_apply]⟩
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ; refine ⟨τ * σ, ?_, by ext x; simp⟩
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, Equiv.Perm.coe_mul,
        Function.comp_apply] at hσ ⊢
      exact ⟨by rw [hσ.1, hτ0], by rw [hσ.2, hτ1]⟩
  have htot : ∑ p ∈ P2, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1) = p)).card = 120 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1))
      (s := Finset.univ) (t := P2) (fun σ _ => mem_filter.mpr ⟨mem_univ _, σ.injective.ne (by decide)⟩)
    have h120 : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  have hP2card : P2.card = 20 := by decide
  rw [Finset.sum_congr rfl heq, Finset.sum_const, hP2card, smul_eq_mul] at htot
  have hmem : (i, j) ∈ P2 := mem_filter.mpr ⟨mem_univ _, hij⟩
  have hres := heq (i, j) hmem
  convert (show (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1) = (i, j))).card = 6 by omega) using 2
  ext σ; simp [Prod.mk.injEq]

private lemma sum_perm_at_zero_one (g : Fin 5 → Fin 5 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 5), g (σ 0) (σ 1) = 6 * ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, g i j := by
  let P2 := Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1))
    (t := P2) (fun σ _ => mem_filter.mpr ⟨mem_univ _, σ.injective.ne (by decide)⟩)]
  have hfib : ∀ p ∈ P2,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1) = p), g (σ 0) (σ 1) = 6 * g p.1 p.2 := by
    rintro ⟨i, j⟩ hp
    have hij : i ≠ j := (mem_filter.mp hp).2
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1) = (i, j)) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = i ∧ σ 1 = j) := by
      ext σ; simp [Prod.mk.injEq]
    rw [hfilt, Finset.sum_congr rfl (fun σ hσ => by rw [(mem_filter.mp hσ).2.1, (mem_filter.mp hσ).2.2])]
    rw [Finset.sum_const, card_perm_at_zero_one hij, nsmul_eq_mul]; norm_num
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sigma' (Finset.univ : Finset (Fin 5)) (fun i => Finset.univ.erase i)]
  refine Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp; exact mem_sigma.mpr ⟨mem_univ i, mem_erase.mpr ⟨(mem_filter.mp hp).2.symm, mem_univ j⟩⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; cases h; rfl
  · rintro ⟨i, j⟩ h; exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_sigma.mp h).2).1.symm⟩, rfl⟩
  · rintro ⟨i, j⟩ _; rfl

/-- Exact 5-part real `Psi_empty` polynomial at `v : ℕ → ℝ` (`m_i = v i`, `x_{ij} = v (edgeVar i j)`). -/
noncomputable def PsiEmptyReal (v : ℕ → ℝ) : ℝ :=
  (∏ i : Fin 5, sVal v i) +
  (∑ i : Fin 5, ((∏ j ∈ Finset.univ.erase i, (sVal v j + v (edgeVar i.val j.val))) -
                 ∏ j ∈ Finset.univ.erase i, sVal v j)) -
  (1 / 12 : ℝ) * ∑ σ : Equiv.Perm (Fin 5), v (edgeVar (σ 0).val (σ 1).val) * sVal v (σ 2) * sVal v (σ 3) * sVal v (σ 4) +
  (1 / 8 : ℝ) * ∑ σ : Equiv.Perm (Fin 5), v (edgeVar (σ 0).val (σ 1).val) * v (edgeVar (σ 2).val (σ 3).val) * sVal v (σ 4) +
  (1 / 4 : ℝ) * ∑ σ : Equiv.Perm (Fin 5), v (edgeVar (σ 0).val (σ 1).val) * v (edgeVar (σ 2).val (σ 3).val) * v (edgeVar (σ 2).val (σ 4).val)

/-- Universal Type `S` lower-bounding function `F_univ(m, x) = Psi_empty(s, x) + T - (3/8) T^2`
    where `T = (m_0 + m_1 + m_2 + m_3 + m_4) / 3`. -/
noncomputable def FUnivReal (v : ℕ → ℝ) : ℝ :=
  PsiEmptyReal v + (∑ i : Fin 5, v i.val) / 3 - (3 / 8 : ℝ) * ((∑ i : Fin 5, v i.val) / 3) ^ 2

private lemma permVars_swap_vert (a b : Fin 5) (u : ℕ → ℝ) (i j : Fin 5)
    (h : Equiv.swap a b i = j) : permVars (Equiv.swap a b) u i.val = u j.val := by
  rw [permVars_vert, h]

private lemma permVars_swap_edge (a b : Fin 5) (u : ℕ → ℝ) {i j k l : Fin 5} (hij : i ≠ j)
    (hi : Equiv.swap a b i = k) (hj : Equiv.swap a b j = l) :
    permVars (Equiv.swap a b) u (edgeVar i.val j.val) = u (edgeVar k.val l.val) := by
  rw [permVars_edge _ _ hij, hi, hj]

lemma avgOrbitBPoly_certS_fCompactB_eq (v : ℕ → ℝ) :
    avgOrbitBPoly certS_fCompactB v = 120 * (FUnivReal v - 2 / 5) := by
  have havg_eq : avgOrbitBPoly certS_fCompactB v = avgFn (evalBPoly · certS_fCompactB) v := rfl
  rw [havg_eq]
  simp_rw [(certS_fCompactB_spec _).2]
  -- Rewrite explicit s3, s4, s3+x03, s4+x04 using sVal and edgeVar
  have hs3 : ∀ u : ℕ → ℝ, 1 - u 3 - u 7 - u 10 - u 12 - u 14 = sVal u 3 := fun u => by
    simp [sVal, Fin.sum_univ_five, edgeVar]; ring
  have hs4 : ∀ u : ℕ → ℝ, 1 - u 4 - u 8 - u 11 - u 13 - u 14 = sVal u 4 := fun u => by
    simp [sVal, Fin.sum_univ_five, edgeVar]; ring
  have hs3p : ∀ u : ℕ → ℝ, 1 - u 3 - u 10 - u 12 - u 14 = sVal u 3 + u 7 := fun u => by
    simp [sVal, Fin.sum_univ_five, edgeVar]; ring
  have hs4p : ∀ u : ℕ → ℝ, 1 - u 4 - u 11 - u 13 - u 14 = sVal u 4 + u 8 := fun u => by
    simp [sVal, Fin.sum_univ_five, edgeVar]; ring
  have hs2 : ∀ u : ℕ → ℝ, sVal u 2 = 1 - u 2 - u 6 - u 9 - u 12 - u 13 := fun u => by
    simp [sVal, Fin.sum_univ_five, edgeVar]; ring
  have hs1 : ∀ u : ℕ → ℝ, sVal u 1 = 1 - u 1 - u 5 - u 9 - u 10 - u 11 := fun u => by
    simp [sVal, Fin.sum_univ_five, edgeVar]; ring
  have hs0 : ∀ u : ℕ → ℝ, sVal u 0 = 1 - u 0 - u 5 - u 6 - u 7 - u 8 := fun u => by
    simp [sVal, Fin.sum_univ_five, edgeVar]; ring
  -- Helper: under swap 3 4, u 13 <-> u 12 while u 0..2, u 5, u 6, u 9 and sVal 3 * sVal 4 are invariant
  have hsw34_core : ∀ (g : (ℕ → ℝ) → ℝ),
      (∀ u, g (permVars (Equiv.swap (3 : Fin 5) 4) u) = g u) →
      avgFn (fun u => sVal u 3 * sVal u 4 * (1 - u 2 - u 6 - u 9 - 2 * u 12) * g u) v =
      avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 * g u) v := by
    intro g hg
    have hdiff : ∀ u : ℕ → ℝ,
        sVal u 3 * sVal u 4 * (1 - u 2 - u 6 - u 9 - 2 * u 12) * g u -
        sVal u 3 * sVal u 4 * sVal u 2 * g u =
        (sVal u 3 * sVal u 4 * u 13 * g u) - (sVal u 3 * sVal u 4 * u 12 * g u) := fun u => by
      rw [hs2 u]; ring
    have h0 : avgFn (fun u => sVal u 3 * sVal u 4 * u 13 * g u) v =
        avgFn (fun u => sVal u 3 * sVal u 4 * u 12 * g u) v := by
      rw [← avgFn_comp (Equiv.swap (3 : Fin 5) 4) (fun u => sVal u 3 * sVal u 4 * u 12 * g u) v]
      apply congrArg (fun f => avgFn f v); funext u
      have h12 : permVars (Equiv.swap (3 : Fin 5) 4) u 12 = u 13 :=
        permVars_swap_edge 3 4 u (i := 2) (j := 3) (k := 2) (l := 4) (by decide) (by decide) (by decide)
      rw [sVal_permVars, sVal_permVars, hg u, h12]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    have heq : avgFn (fun u => sVal u 3 * sVal u 4 * (1 - u 2 - u 6 - u 9 - 2 * u 12) * g u) v -
        avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 * g u) v = 0 := by
      rw [← avgFn_sub]; simp_rw [hdiff]; rw [avgFn_sub, h0, sub_self]
    linarith
  -- Step A: undo s2c -> sVal 2 on tCore
  have hA : avgFn (fun u => sVal u 3 * sVal u 4 * (1 - u 2 - u 6 - u 9 - 2 * u 12) *
      ((1 - u 0 - 4 * u 5) * (1 - u 1 - u 5 - 3 * u 9) * 120 +
       (1 - u 1 - u 5 - 3 * u 9) * (-600) + (-1200) * u 5)) v =
      avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
        ((1 - u 0 - 4 * u 5) * (1 - u 1 - u 5 - 3 * u 9) * 120 +
         (1 - u 1 - u 5 - 3 * u 9) * (-600) + (-1200) * u 5)) v := by
    refine hsw34_core _ (fun u => ?_)
    have h0 : permVars (Equiv.swap (3 : Fin 5) 4) u 0 = u 0 := permVars_swap_vert 3 4 u 0 0 (by decide)
    have h1 : permVars (Equiv.swap (3 : Fin 5) 4) u 1 = u 1 := permVars_swap_vert 3 4 u 1 1 (by decide)
    have h5 : permVars (Equiv.swap (3 : Fin 5) 4) u 5 = u 5 :=
      permVars_swap_edge 3 4 u (i := 0) (j := 1) (k := 0) (l := 1) (by decide) (by decide) (by decide)
    have h9 : permVars (Equiv.swap (3 : Fin 5) 4) u 9 = u 9 :=
      permVars_swap_edge 3 4 u (i := 1) (j := 2) (k := 1) (l := 2) (by decide) (by decide) (by decide)
    rw [h0, h1, h5, h9]
  -- Step B: undo s1c -> sVal 1 inside tCore (using swaps 2 3 and 2 4)
  have hB : avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
      ((1 - u 0 - 4 * u 5) * (1 - u 1 - u 5 - 3 * u 9) * 120 +
       (1 - u 1 - u 5 - 3 * u 9) * (-600) + (-1200) * u 5)) v =
      avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
        ((1 - u 0 - 4 * u 5) * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5)) v := by
    let hfac : (ℕ → ℝ) → ℝ := fun u => (1 - u 0 - 4 * u 5) * 120 + (-600)
    have h10 : avgFn (fun u => sVal u 2 * sVal u 3 * sVal u 4 * u 10 * hfac u) v =
        avgFn (fun u => sVal u 2 * sVal u 3 * sVal u 4 * u 9 * hfac u) v := by
      rw [← avgFn_comp (Equiv.swap (2 : Fin 5) 3) (fun u => sVal u 2 * sVal u 3 * sVal u 4 * u 9 * hfac u) v]
      apply congrArg (fun f => avgFn f v); funext u
      have h0 : permVars (Equiv.swap (2 : Fin 5) 3) u 0 = u 0 := permVars_swap_vert 2 3 u 0 0 (by decide)
      have h5 : permVars (Equiv.swap (2 : Fin 5) 3) u 5 = u 5 :=
        permVars_swap_edge 2 3 u (i := 0) (j := 1) (k := 0) (l := 1) (by decide) (by decide) (by decide)
      have h9 : permVars (Equiv.swap (2 : Fin 5) 3) u 9 = u 10 :=
        permVars_swap_edge 2 3 u (i := 1) (j := 2) (k := 1) (l := 3) (by decide) (by decide) (by decide)
      have h4 : Equiv.swap (2 : Fin 5) 3 4 = 4 := by decide
      simp only [hfac, sVal_permVars, h0, h5, h9, h4, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    have h11 : avgFn (fun u => sVal u 2 * sVal u 3 * sVal u 4 * u 11 * hfac u) v =
        avgFn (fun u => sVal u 2 * sVal u 3 * sVal u 4 * u 9 * hfac u) v := by
      rw [← avgFn_comp (Equiv.swap (2 : Fin 5) 4) (fun u => sVal u 2 * sVal u 3 * sVal u 4 * u 9 * hfac u) v]
      apply congrArg (fun f => avgFn f v); funext u
      have h0 : permVars (Equiv.swap (2 : Fin 5) 4) u 0 = u 0 := permVars_swap_vert 2 4 u 0 0 (by decide)
      have h5 : permVars (Equiv.swap (2 : Fin 5) 4) u 5 = u 5 :=
        permVars_swap_edge 2 4 u (i := 0) (j := 1) (k := 0) (l := 1) (by decide) (by decide) (by decide)
      have h9 : permVars (Equiv.swap (2 : Fin 5) 4) u 9 = u 11 :=
        permVars_swap_edge 2 4 u (i := 1) (j := 2) (k := 1) (l := 4) (by decide) (by decide) (by decide)
      have h3 : Equiv.swap (2 : Fin 5) 4 3 = 3 := by decide
      simp only [hfac, sVal_permVars, h0, h5, h9, h3, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    have hdiff : ∀ u : ℕ → ℝ,
        sVal u 3 * sVal u 4 * sVal u 2 *
          ((1 - u 0 - 4 * u 5) * (1 - u 1 - u 5 - 3 * u 9) * 120 + (1 - u 1 - u 5 - 3 * u 9) * (-600) + (-1200) * u 5) -
        sVal u 3 * sVal u 4 * sVal u 2 *
          ((1 - u 0 - 4 * u 5) * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5) =
        (sVal u 2 * sVal u 3 * sVal u 4 * u 10 * hfac u - sVal u 2 * sVal u 3 * sVal u 4 * u 9 * hfac u) +
        (sVal u 2 * sVal u 3 * sVal u 4 * u 11 * hfac u - sVal u 2 * sVal u 3 * sVal u 4 * u 9 * hfac u) := fun u => by
      rw [hs1 u]; dsimp only [hfac]; ring
    have heq : avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
        ((1 - u 0 - 4 * u 5) * (1 - u 1 - u 5 - 3 * u 9) * 120 + (1 - u 1 - u 5 - 3 * u 9) * (-600) + (-1200) * u 5)) v -
      avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
        ((1 - u 0 - 4 * u 5) * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5)) v = 0 := by
      rw [← avgFn_sub]; simp_rw [hdiff]; rw [avgFn_add, avgFn_sub, avgFn_sub, h10, h11]; ring
    linarith
  -- Step C: undo s0c -> sVal 0 inside 120 * (1 - u 0 - 4*u 5) * s1 * s2 * s3 * s4
  have hC : avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
      ((1 - u 0 - 4 * u 5) * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5)) v =
      avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
        (sVal u 0 * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5)) v := by
    have h6 : avgFn (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 6) v =
        avgFn (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5) v := by
      rw [← avgFn_comp (Equiv.swap (1 : Fin 5) 2) (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5) v]
      apply congrArg (fun f => avgFn f v); funext u
      have h5 : permVars (Equiv.swap (1 : Fin 5) 2) u 5 = u 6 :=
        permVars_swap_edge 1 2 u (i := 0) (j := 1) (k := 0) (l := 2) (by decide) (by decide) (by decide)
      have h3 : Equiv.swap (1 : Fin 5) 2 3 = 3 := by decide
      have h4 : Equiv.swap (1 : Fin 5) 2 4 = 4 := by decide
      simp only [sVal_permVars, h5, h3, h4, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    have h7 : avgFn (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 7) v =
        avgFn (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5) v := by
      rw [← avgFn_comp (Equiv.swap (1 : Fin 5) 3) (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5) v]
      apply congrArg (fun f => avgFn f v); funext u
      have h5 : permVars (Equiv.swap (1 : Fin 5) 3) u 5 = u 7 :=
        permVars_swap_edge 1 3 u (i := 0) (j := 1) (k := 0) (l := 3) (by decide) (by decide) (by decide)
      have h2 : Equiv.swap (1 : Fin 5) 3 2 = 2 := by decide
      have h4 : Equiv.swap (1 : Fin 5) 3 4 = 4 := by decide
      simp only [sVal_permVars, h5, h2, h4, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    have h8 : avgFn (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 8) v =
        avgFn (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5) v := by
      rw [← avgFn_comp (Equiv.swap (1 : Fin 5) 4) (fun u => sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5) v]
      apply congrArg (fun f => avgFn f v); funext u
      have h5 : permVars (Equiv.swap (1 : Fin 5) 4) u 5 = u 8 :=
        permVars_swap_edge 1 4 u (i := 0) (j := 1) (k := 0) (l := 4) (by decide) (by decide) (by decide)
      have h2 : Equiv.swap (1 : Fin 5) 4 2 = 2 := by decide
      have h3 : Equiv.swap (1 : Fin 5) 4 3 = 3 := by decide
      simp only [sVal_permVars, h5, h2, h3, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    have hdiff : ∀ u : ℕ → ℝ,
        sVal u 3 * sVal u 4 * sVal u 2 * ((1 - u 0 - 4 * u 5) * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5) -
        sVal u 3 * sVal u 4 * sVal u 2 * (sVal u 0 * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5) =
        120 * ((sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 6 - sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5) +
               (sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 7 - sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5) +
               (sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 8 - sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4 * u 5)) := fun u => by
      rw [hs0 u]; ring
    have heq : avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
        ((1 - u 0 - 4 * u 5) * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5)) v -
      avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
        (sVal u 0 * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5)) v = 0 := by
      rw [← avgFn_sub]; simp_rw [hdiff]
      rw [avgFn_const_mul, avgFn_add, avgFn_add, avgFn_sub, avgFn_sub, avgFn_sub, h6, h7, h8]; ring
    linarith
  -- Step D: undo s2p02c and s1p01c on tP1
  have hD : avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * (1 - u 2 - u 9 - 2 * u 12) * (1 - u 1 - 3 * u 9) * 600) v =
      avgFn (fun u => (sVal u 1 + u 5) * (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * 600) v := by
    have hD1 : avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * (1 - u 2 - u 9 - 2 * u 12) * (1 - u 1 - 3 * u 9) * 600) v =
        avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * (sVal u 2 + u 6) * (1 - u 1 - 3 * u 9) * 600) v := by
      have h0 : avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 13 * (1 - u 1 - 3 * u 9)) v =
          avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 12 * (1 - u 1 - 3 * u 9)) v := by
        rw [← avgFn_comp (Equiv.swap (3 : Fin 5) 4) (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 12 * (1 - u 1 - 3 * u 9)) v]
        apply congrArg (fun f => avgFn f v); funext u
        have h1 : permVars (Equiv.swap (3 : Fin 5) 4) u 1 = u 1 := permVars_swap_vert 3 4 u 1 1 (by decide)
        have h7 : permVars (Equiv.swap (3 : Fin 5) 4) u 7 = u 8 :=
          permVars_swap_edge 3 4 u (i := 0) (j := 3) (k := 0) (l := 4) (by decide) (by decide) (by decide)
        have h8 : permVars (Equiv.swap (3 : Fin 5) 4) u 8 = u 7 :=
          permVars_swap_edge 3 4 u (i := 0) (j := 4) (k := 0) (l := 3) (by decide) (by decide) (by decide)
        have h9 : permVars (Equiv.swap (3 : Fin 5) 4) u 9 = u 9 :=
          permVars_swap_edge 3 4 u (i := 1) (j := 2) (k := 1) (l := 2) (by decide) (by decide) (by decide)
        have h12 : permVars (Equiv.swap (3 : Fin 5) 4) u 12 = u 13 :=
          permVars_swap_edge 3 4 u (i := 2) (j := 3) (k := 2) (l := 4) (by decide) (by decide) (by decide)
        simp only [sVal_permVars, h1, h7, h8, h9, h12, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
      have hdiff : ∀ u : ℕ → ℝ,
          (sVal u 3 + u 7) * (sVal u 4 + u 8) * (1 - u 2 - u 9 - 2 * u 12) * (1 - u 1 - 3 * u 9) * 600 -
          (sVal u 3 + u 7) * (sVal u 4 + u 8) * (sVal u 2 + u 6) * (1 - u 1 - 3 * u 9) * 600 =
          600 * ((sVal u 3 + u 7) * (sVal u 4 + u 8) * u 13 * (1 - u 1 - 3 * u 9) -
                 (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 12 * (1 - u 1 - 3 * u 9)) := fun u => by
        rw [hs2 u]; ring
      have heq : avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * (1 - u 2 - u 9 - 2 * u 12) * (1 - u 1 - 3 * u 9) * 600) v -
          avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * (sVal u 2 + u 6) * (1 - u 1 - 3 * u 9) * 600) v = 0 := by
        rw [← avgFn_sub]; simp_rw [hdiff]; rw [avgFn_const_mul, avgFn_sub, h0]; ring
      linarith
    have hD2 : avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * (sVal u 2 + u 6) * (1 - u 1 - 3 * u 9) * 600) v =
        avgFn (fun u => (sVal u 1 + u 5) * (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * 600) v := by
      have h10 : avgFn (fun u => (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 10) v =
          avgFn (fun u => (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 9) v := by
        rw [← avgFn_comp (Equiv.swap (2 : Fin 5) 3) (fun u => (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 9) v]
        apply congrArg (fun f => avgFn f v); funext u
        have h6 : permVars (Equiv.swap (2 : Fin 5) 3) u 6 = u 7 :=
          permVars_swap_edge 2 3 u (i := 0) (j := 2) (k := 0) (l := 3) (by decide) (by decide) (by decide)
        have h7 : permVars (Equiv.swap (2 : Fin 5) 3) u 7 = u 6 :=
          permVars_swap_edge 2 3 u (i := 0) (j := 3) (k := 0) (l := 2) (by decide) (by decide) (by decide)
        have h8 : permVars (Equiv.swap (2 : Fin 5) 3) u 8 = u 8 :=
          permVars_swap_edge 2 3 u (i := 0) (j := 4) (k := 0) (l := 4) (by decide) (by decide) (by decide)
        have h9 : permVars (Equiv.swap (2 : Fin 5) 3) u 9 = u 10 :=
          permVars_swap_edge 2 3 u (i := 1) (j := 2) (k := 1) (l := 3) (by decide) (by decide) (by decide)
        have h4 : Equiv.swap (2 : Fin 5) 3 4 = 4 := by decide
        simp only [sVal_permVars, h6, h7, h8, h9, h4, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
      have h11 : avgFn (fun u => (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 11) v =
          avgFn (fun u => (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 9) v := by
        rw [← avgFn_comp (Equiv.swap (2 : Fin 5) 4) (fun u => (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 9) v]
        apply congrArg (fun f => avgFn f v); funext u
        have h6 : permVars (Equiv.swap (2 : Fin 5) 4) u 6 = u 8 :=
          permVars_swap_edge 2 4 u (i := 0) (j := 2) (k := 0) (l := 4) (by decide) (by decide) (by decide)
        have h7 : permVars (Equiv.swap (2 : Fin 5) 4) u 7 = u 7 :=
          permVars_swap_edge 2 4 u (i := 0) (j := 3) (k := 0) (l := 3) (by decide) (by decide) (by decide)
        have h8 : permVars (Equiv.swap (2 : Fin 5) 4) u 8 = u 6 :=
          permVars_swap_edge 2 4 u (i := 0) (j := 4) (k := 0) (l := 2) (by decide) (by decide) (by decide)
        have h9 : permVars (Equiv.swap (2 : Fin 5) 4) u 9 = u 11 :=
          permVars_swap_edge 2 4 u (i := 1) (j := 2) (k := 1) (l := 4) (by decide) (by decide) (by decide)
        have h3 : Equiv.swap (2 : Fin 5) 4 3 = 3 := by decide
        simp only [sVal_permVars, h6, h7, h8, h9, h3, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
      have hdiff : ∀ u : ℕ → ℝ,
          (sVal u 3 + u 7) * (sVal u 4 + u 8) * (sVal u 2 + u 6) * (1 - u 1 - 3 * u 9) * 600 -
          (sVal u 1 + u 5) * (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * 600 =
          600 * (((sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 10 -
                  (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 9) +
                 ((sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 11 -
                  (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * u 9)) := fun u => by
        rw [hs1 u]; ring
      have heq : avgFn (fun u => (sVal u 3 + u 7) * (sVal u 4 + u 8) * (sVal u 2 + u 6) * (1 - u 1 - 3 * u 9) * 600) v -
          avgFn (fun u => (sVal u 1 + u 5) * (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * 600) v = 0 := by
        rw [← avgFn_sub]; simp_rw [hdiff]; rw [avgFn_const_mul, avgFn_add, avgFn_sub, avgFn_sub, h10, h11]; ring
      linarith
    exact hD1.trans hD2
  -- Now evaluate each piece of avgFn directly against 120 * (FUnivReal v - 2/5)
  have hP1 : avgFn (fun u => sVal u 0 * sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4) v =
      ∏ i : Fin 5, sVal v i := by
    have hprod : ∀ τ : Equiv.Perm (Fin 5),
        sVal (permVars τ v) 0 * sVal (permVars τ v) 1 * sVal (permVars τ v) 2 *
        sVal (permVars τ v) 3 * sVal (permVars τ v) 4 = ∏ i : Fin 5, sVal v i := fun τ => by
      simp_rw [sVal_permVars]
      have := Equiv.prod_comp τ (fun i : Fin 5 => sVal v i)
      rw [← this, Fin.prod_univ_five]
    unfold avgFn; simp_rw [hprod]
    have hcard : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) = 120 := by norm_num [Fintype.card_perm, Nat.factorial]
    simp [hcard]
  have hP2_term : ∀ τ : Equiv.Perm (Fin 5),
      (sVal (permVars τ v) 1 + permVars τ v 5) * (sVal (permVars τ v) 2 + permVars τ v 6) *
      (sVal (permVars τ v) 3 + permVars τ v 7) * (sVal (permVars τ v) 4 + permVars τ v 8) -
      sVal (permVars τ v) 1 * sVal (permVars τ v) 2 * sVal (permVars τ v) 3 * sVal (permVars τ v) 4 =
      (∏ j ∈ Finset.univ.erase (τ 0), (sVal v j + v (edgeVar (τ 0).val j.val))) -
      ∏ j ∈ Finset.univ.erase (τ 0), sVal v j := fun τ => by
    have he : ∀ k : Fin 5, k ≠ 0 → permVars τ v (edgeVar 0 k.val) = v (edgeVar (τ 0).val (τ k).val) :=
      fun k hk => permVars_edge τ v hk.symm
    have h5 : permVars τ v 5 = v (edgeVar (τ 0).val (τ 1).val) := by simpa [edgeVar] using he 1 (by decide)
    have h6 : permVars τ v 6 = v (edgeVar (τ 0).val (τ 2).val) := by simpa [edgeVar] using he 2 (by decide)
    have h7 : permVars τ v 7 = v (edgeVar (τ 0).val (τ 3).val) := by simpa [edgeVar] using he 3 (by decide)
    have h8 : permVars τ v 8 = v (edgeVar (τ 0).val (τ 4).val) := by simpa [edgeVar] using he 4 (by decide)
    have hbij : ∀ f : Fin 5 → ℝ, ∏ j ∈ Finset.univ.erase (τ 0), f j = f (τ 1) * f (τ 2) * f (τ 3) * f (τ 4) := by
      intro f
      have hsub : Finset.univ.erase (τ 0) = (Finset.univ.erase (0 : Fin 5)).image τ := by
        ext x; simp only [mem_erase, mem_univ, and_true, mem_image]
        exact ⟨fun hx => ⟨τ.symm x, fun h => hx (by rw [← h, τ.apply_symm_apply]), τ.apply_symm_apply x⟩,
          fun ⟨y, hy, h⟩ => h ▸ τ.injective.ne hy⟩
      rw [hsub, Finset.prod_image (fun a _ b _ h => τ.injective h)]
      have he0 : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
      rw [he0]; simp [Finset.prod_insert, mul_assoc]
    simp_rw [sVal_permVars, h5, h6, h7, h8, hbij]
  have hP2 : 600 * avgFn (fun u =>
      (sVal u 1 + u 5) * (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) -
      sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4) v =
      120 * ∑ i : Fin 5, ((∏ j ∈ Finset.univ.erase i, (sVal v j + v (edgeVar i.val j.val))) -
        ∏ j ∈ Finset.univ.erase i, sVal v j) := by
    unfold avgFn; dsimp only; simp_rw [hP2_term]
    rw [sum_perm_at_zero (fun i => (∏ j ∈ Finset.univ.erase i, (sVal v j + v (edgeVar i.val j.val))) -
      ∏ j ∈ Finset.univ.erase i, sVal v j)]
    ring
  have hP3 : avgFn (fun u => u 5 * sVal u 2 * sVal u 3 * sVal u 4) v =
      (1 / 120 : ℝ) * ∑ σ : Equiv.Perm (Fin 5), v (edgeVar (σ 0).val (σ 1).val) * sVal v (σ 2) * sVal v (σ 3) * sVal v (σ 4) := by
    unfold avgFn; apply congrArg ((1 / 120 : ℝ) * ·); refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    have h5 : permVars σ v 5 = v (edgeVar (σ 0).val (σ 1).val) :=
      permVars_edge σ v (i := 0) (j := 1) (by decide)
    rw [h5, sVal_permVars, sVal_permVars, sVal_permVars]
  have hP4 : avgFn (fun u => u 5 * u 12 * sVal u 4) v =
      (1 / 120 : ℝ) * ∑ σ : Equiv.Perm (Fin 5), v (edgeVar (σ 0).val (σ 1).val) * v (edgeVar (σ 2).val (σ 3).val) * sVal v (σ 4) := by
    unfold avgFn; apply congrArg ((1 / 120 : ℝ) * ·); refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    have h5 : permVars σ v 5 = v (edgeVar (σ 0).val (σ 1).val) :=
      permVars_edge σ v (i := 0) (j := 1) (by decide)
    have h12 : permVars σ v 12 = v (edgeVar (σ 2).val (σ 3).val) :=
      permVars_edge σ v (i := 2) (j := 3) (by decide)
    rw [h5, h12, sVal_permVars]
  have hP5 : avgFn (fun u => u 5 * u 12 * u 13) v =
      (1 / 120 : ℝ) * ∑ σ : Equiv.Perm (Fin 5), v (edgeVar (σ 0).val (σ 1).val) * v (edgeVar (σ 2).val (σ 3).val) * v (edgeVar (σ 2).val (σ 4).val) := by
    unfold avgFn; apply congrArg ((1 / 120 : ℝ) * ·); refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    have h5 : permVars σ v 5 = v (edgeVar (σ 0).val (σ 1).val) :=
      permVars_edge σ v (i := 0) (j := 1) (by decide)
    have h12 : permVars σ v 12 = v (edgeVar (σ 2).val (σ 3).val) :=
      permVars_edge σ v (i := 2) (j := 3) (by decide)
    have h13 : permVars σ v 13 = v (edgeVar (σ 2).val (σ 4).val) :=
      permVars_edge σ v (i := 2) (j := 4) (by decide)
    rw [h5, h12, h13]
  have hM1 : avgFn (fun u => u 0) v = (1 / 5 : ℝ) * ∑ i : Fin 5, v i.val := by
    unfold avgFn; dsimp only
    have h : ∀ σ : Equiv.Perm (Fin 5), permVars σ v 0 = v (σ 0).val := fun σ => permVars_vert σ v 0
    simp_rw [h, sum_perm_at_zero (fun i : Fin 5 => v i.val)]; ring
  have hM2 : avgFn (fun u => (u 0) ^ 2) v = (1 / 5 : ℝ) * ∑ i : Fin 5, (v i.val) ^ 2 := by
    unfold avgFn; dsimp only
    have h : ∀ σ : Equiv.Perm (Fin 5), permVars σ v 0 = v (σ 0).val := fun σ => permVars_vert σ v 0
    simp_rw [h, sum_perm_at_zero (fun i : Fin 5 => (v i.val) ^ 2)]; ring
  have hM12 : avgFn (fun u => u 0 * u 1) v = (1 / 20 : ℝ) * ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, v i.val * v j.val := by
    unfold avgFn; dsimp only
    have h0 : ∀ σ : Equiv.Perm (Fin 5), permVars σ v 0 = v (σ 0).val := fun σ => permVars_vert σ v 0
    have h1 : ∀ σ : Equiv.Perm (Fin 5), permVars σ v 1 = v (σ 1).val := fun σ => permVars_vert σ v 1
    simp_rw [h0, h1, sum_perm_at_zero_one (fun i j : Fin 5 => v i.val * v j.val)]; ring
  have hMsq : (∑ i : Fin 5, v i.val) ^ 2 =
      (∑ i : Fin 5, (v i.val) ^ 2) + ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, v i.val * v j.val := by
    simp only [sq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomm : ∑ j : Fin 5, v j.val * v i.val = ∑ j : Fin 5, v i.val * v j.val :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm, ← Finset.add_sum_erase Finset.univ (fun j : Fin 5 => v i.val * v j.val) (mem_univ i)]
  -- Combine all pieces cleanly
  simp_rw [hs3, hs4, hs3p, hs4p]
  rw [avgFn_add, avgFn_add, avgFn_add, hA, hB, hC, hD]
  have hsplit_core : avgFn (fun u => sVal u 3 * sVal u 4 * sVal u 2 *
      (sVal u 0 * sVal u 1 * 120 + sVal u 1 * (-600) + (-1200) * u 5)) v +
      avgFn (fun u => (sVal u 1 + u 5) * (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) * 600) v =
      120 * avgFn (fun u => sVal u 0 * sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4) v +
      600 * avgFn (fun u => (sVal u 1 + u 5) * (sVal u 2 + u 6) * (sVal u 3 + u 7) * (sVal u 4 + u 8) -
        sVal u 1 * sVal u 2 * sVal u 3 * sVal u 4) v -
      1200 * avgFn (fun u => u 5 * sVal u 2 * sVal u 3 * sVal u 4) v := by
    rw [← avgFn_const_mul 120, ← avgFn_const_mul 600, ← avgFn_const_mul 1200,
        ← avgFn_add, ← avgFn_add, ← avgFn_sub]
    apply congrArg (fun f => avgFn f v); funext u; ring
  have hmatch_eq : avgFn (fun u => sVal u 4 * (1800 * (u 5 * u 12))) v =
      1800 * avgFn (fun u => u 5 * u 12 * sVal u 4) v := by
    rw [← avgFn_const_mul]; apply congrArg (fun f => avgFn f v); funext u; ring
  have hrest_eq : avgFn (fun u => -48 + 200 * u 0 - 25 * (u 0) ^ 2 - 100 * (u 0 * u 1) + 3600 * (u 5 * u 12 * u 13)) v =
      -48 + 200 * avgFn (fun u => u 0) v - 25 * avgFn (fun u => (u 0) ^ 2) v -
      100 * avgFn (fun u => u 0 * u 1) v + 3600 * avgFn (fun u => u 5 * u 12 * u 13) v := by
    rw [avgFn_add, avgFn_sub, avgFn_sub, avgFn_add, avgFn_const,
        avgFn_const_mul, avgFn_const_mul, avgFn_const_mul, avgFn_const_mul]
  rw [hsplit_core, hmatch_eq, hrest_eq, hP1, hP2, hP3, hP4, hP5, hM1, hM2, hM12]
  unfold FUnivReal PsiEmptyReal
  rw [div_pow, hMsq]; ring

/-- **Tightened Certified Type `S` Inequality (Zero-Recomputation Residual Upgrade):**
    Retaining the exact integer L1-slack margin `948450876882200` over `120 * 2 * 10^14` yields
    `F_univ(v) ≥ 2/5 + 4742254384411/120000000000000 = 52742254384411/120000000000000`
    (`≈ 0.4395187865 > Ω_T ≈ 0.4345828842`), verified in pure Lean kernel (`0` `native_decide`). -/
theorem F_univ_ge_residual {v : ℕ → ℝ} (hv : TypeSValid v) :
    (52742254384411 / 120000000000000 : ℝ) ≤ FUnivReal v := by
  have h := avgOrbitBPoly_certS_fCompactB_margin hv
  rw [avgOrbitBPoly_certS_fCompactB_eq] at h
  norm_num at h ⊢
  linarith only [h]

/-- **Main Certified Type `S` Inequality (`arXiv:2612.00371v1` §7.1 Type `S` Breakthrough, v1.0.0 compatibility):**
    For every valid Type `S` coordinate tuple `v : ℕ → ℝ` (`0 ≤ v_k ≤ 1`, `s_i ≥ 0`, `q_i ≥ 0`),
    `F_univ(v) ≥ 2/5`. -/
theorem F_univ_ge_two_fifths {v : ℕ → ℝ} (hv : TypeSValid v) :
    (2 / 5 : ℝ) ≤ FUnivReal v :=
  le_trans (by norm_num) (F_univ_ge_residual hv)

#print axioms certS_l1_slack_exact
#print axioms F_univ_ge_residual

end FUnivMain

end BipartiteChoice
