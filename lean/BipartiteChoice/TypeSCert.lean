import BipartiteChoice.Poly

/-!
# BipartiteChoice — Module 4a Base: Exact `S_5`-Orbit Engine & Type `S` Certificate Tables (`BipartiteChoice/TypeSCert.lean`)

Zero-`sorry`, zero-`native_decide` kernel foundation for the 46-`g`-group / 112-square
`S_5`-symmetric L1-slack certificate proving `F_univ(m, x) ≥ 2/5` on all `[0, 1]^15`
with `s_i ≥ 0` and `q_i = ∑ m - 3 m_i ≥ 0`:
1. Structurally recursive `sqPoly` and `sumWeightedSq` over base-8 bitpacked `SPoly`.
2. `S_5` action (`permVars`, `remapMonom`, `avgOrbit`), 9-comparator vertex-signature
   sorting network + 16-pattern `canonDirect` (`≤ 3.87` avg perms/monomial), `canonBPoly`,
   and L1-slack soundness (`c0_rem ≥ neg_L1 → 0 ≤ avgOrbitPoly`).
3. The 25 exact linear forms (`cM0..cSumM`) and all 46 `g`-group / 112-square exact integer
   tables (`certS_sq_0..45`), exported for chunked kernel reduction across `TypeSCert1`..`TypeSCert8`.
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Fast Exact Squaring (`sqPoly`) and Weighted Sums of Squares (`sumWeightedSq`) -/

section SquarePoly

/-- Fast sorted square `L²` of a sparse polynomial using `m + m'` diagonal + doubled cross terms. -/
def sqPoly : SPoly → SPoly
  | [] => []
  | (m, c) :: rest =>
    mergeAdd ((m + m, c * c) :: rest.map (fun t => (m + t.1, 2 * c * t.2))) (sqPoly rest)

/-- Sum of positively weighted squares `∑ (w, L) ∈ sqs, w * L²`. -/
def sumWeightedSq : List (ℤ × SPoly) → SPoly
  | [] => []
  | (w, L) :: rest => mergeAdd (scalePoly w (sqPoly L)) (sumWeightedSq rest)

lemma boundedPoly_sqPoly {d : ℕ} (hd : d + d < 8) :
    ∀ {p : SPoly}, BoundedPoly d p → BoundedPoly (d + d) (sqPoly p)
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | (m, c) :: rest, hp => by
    have hm := hp (m, c) (List.mem_cons_self ..)
    dsimp only at hm
    have hrest : BoundedPoly d rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hhead : BoundedPoly (d + d) ((m + m, c * c) :: rest.map (fun t => (m + t.1, 2 * c * t.2))) := by
      intro x hx; simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨t, ht, rfl⟩
      · obtain ⟨hlt, hsd⟩ := sumDigitsAux_add 16 m m hm.1 hm.1 (by unfold sumDigits at hm; omega)
        exact ⟨hlt, by unfold sumDigits; dsimp only; rw [hsd]; unfold sumDigits at hm; omega⟩
      · have ht' := hrest t ht
        obtain ⟨hlt, hsd⟩ := sumDigitsAux_add 16 m t.1 hm.1 ht'.1 (by unfold sumDigits at hm ht'; omega)
        exact ⟨hlt, by unfold sumDigits; dsimp only; rw [hsd]; unfold sumDigits at hm ht'; omega⟩
    exact boundedPoly_mergeAdd hhead (boundedPoly_sqPoly hd hrest)

lemma evalPoly_sqPoly (v : ℕ → ℝ) {d : ℕ} (hd : d + d < 8) :
    ∀ {p : SPoly}, BoundedPoly d p → evalPoly v (sqPoly p) = (evalPoly v p) ^ 2
  | [], _ => by simp [sqPoly, evalPoly]
  | (m, c) :: rest, hp => by
    have hm := hp (m, c) (List.mem_cons_self ..)
    have hrest : BoundedPoly d rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hcross : ∀ (xs : SPoly), BoundedPoly d xs →
        evalPoly v (xs.map (fun t => (m + t.1, 2 * c * t.2))) =
          2 * (c : ℝ) * evalMonom v m * evalPoly v xs := by
      intro xs; induction xs with
      | nil => intro _; simp [evalPoly]
      | cons t r ih =>
        intro hxs
        have ht := hxs t (List.mem_cons_self ..)
        simp only [List.map_cons, evalPoly]
        rw [evalMonom_add v hm.1 ht.1 (by omega), ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))]
        push_cast; ring
    simp only [sqPoly, evalPoly_mergeAdd, evalPoly]
    rw [evalMonom_add v hm.1 hm.1 (by omega), hcross rest hrest, evalPoly_sqPoly v hd hrest]
    push_cast; ring

lemma boundedPoly_sumWeightedSq {d : ℕ} (hd : d + d < 8) :
    ∀ {sqs : List (ℤ × SPoly)}, (∀ x ∈ sqs, BoundedPoly d x.2) →
      BoundedPoly (d + d) (sumWeightedSq sqs)
  | [], _ => fun _ h => (List.not_mem_nil h).elim
  | (w, L) :: _rest, hsqs =>
    boundedPoly_mergeAdd
      (boundedPoly_scalePoly w (boundedPoly_sqPoly hd (hsqs (w, L) (List.mem_cons_self ..))))
      (boundedPoly_sumWeightedSq hd (fun x hx => hsqs x (List.mem_cons_of_mem _ hx)))

lemma evalPoly_sumWeightedSq_nonneg (v : ℕ → ℝ) {d : ℕ} (hd : d + d < 8) :
    ∀ {sqs : List (ℤ × SPoly)},
      (∀ x ∈ sqs, 0 ≤ x.1 ∧ BoundedPoly d x.2) →
      0 ≤ evalPoly v (sumWeightedSq sqs)
  | [], _ => by simp [sumWeightedSq, evalPoly]
  | (w, L) :: rest, hsqs => by
    have h1 := hsqs (w, L) (List.mem_cons_self ..)
    have h2 := evalPoly_sumWeightedSq_nonneg v hd (fun x hx => hsqs x (List.mem_cons_of_mem _ hx))
    simp only [sumWeightedSq, evalPoly_mergeAdd, evalPoly_scalePoly]
    rw [evalPoly_sqPoly v hd h1.2]
    have hw : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast h1.1
    nlinarith [sq_nonneg (evalPoly v L)]

/-- Computable check that all weights are nonnegative and all linear forms have degree `≤ 1`. -/
def checkWeightedSq1 (sqs : List (ℤ × SPoly)) : Bool :=
  sqs.all (fun x => decide (0 ≤ x.1) && checkBoundedPoly 1 x.2)

lemma weightedSq1_of_check {sqs : List (ℤ × SPoly)} (h : checkWeightedSq1 sqs = true) :
    ∀ x ∈ sqs, 0 ≤ x.1 ∧ BoundedPoly 1 x.2 := by
  intro x hx
  have h1 := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, boundedPoly_of_check h1.2⟩

end SquarePoly

/-! ### 2. `S_5` Action, 9-Comparator Sorting Network, 16-Pattern `canonDirect`, and L1-Slack Soundness -/

section S5OrbitCanon

/-- Symmetric unordered pair index in `{5, ..., 14}` for distinct vertices `a, b ∈ {0, ..., 4}`. -/
def edgeVar (a b : ℕ) : ℕ :=
  let u := min a b; let w := max a b
  match u, w with
  | 0, 1 => 5  | 0, 2 => 6  | 0, 3 => 7  | 0, 4 => 8
  | 1, 2 => 9  | 1, 3 => 10 | 1, 4 => 11
  | 2, 3 => 12 | 2, 4 => 13 | 3, 4 => 14
  | _, _ => 15

/-- Map variable index `k ∈ 0..14` under a vertex map `f : ℕ → ℕ` on `{0..4}`. -/
def varMap5 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4
  | 5 => edgeVar (f 0) (f 1) | 6 => edgeVar (f 0) (f 2)
  | 7 => edgeVar (f 0) (f 3) | 8 => edgeVar (f 0) (f 4)
  | 9 => edgeVar (f 1) (f 2) | 10 => edgeVar (f 1) (f 3)
  | 11 => edgeVar (f 1) (f 4) | 12 => edgeVar (f 2) (f 3)
  | 13 => edgeVar (f 2) (f 4) | 14 => edgeVar (f 3) (f 4)
  | k => k

/-- Action of `σ : Equiv.Perm (Fin 5)` on variable indices `ℕ → ℕ`. -/
def permIdx5 (σ : Equiv.Perm (Fin 5)) (k : ℕ) : ℕ :=
  varMap5 (fun i => if h : i < 5 then (σ ⟨i, h⟩).val else i) k

/-- Action of `σ : Equiv.Perm (Fin 5)` on evaluation vectors `v : ℕ → ℝ`. -/
def permVars (σ : Equiv.Perm (Fin 5)) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  v (permIdx5 σ k)

/-- Structurally recursive monomial remapping under `g : ℕ → ℕ`. -/
def remapMonomAux (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, idx, n =>
    if n == 0 then 0 else (n % 8) * 8 ^ (g idx) + remapMonomAux g fuel (idx + 1) (n / 8)

def remapMonom (g : ℕ → ℕ) (m : ℕ) : ℕ :=
  remapMonomAux g 16 0 m

private lemma sumDigits_mul_pow8 {e j : ℕ} (he : e < 8) (hj : j < 16) :
    e * 8 ^ j < 8 ^ 16 ∧ sumDigits (e * 8 ^ j) = e := by
  have hz : ∀ k, sumDigitsAux k 0 = 0 := fun k => by cases k <;> rfl
  have go : ∀ (fuel j : ℕ), j < fuel → e * 8 ^ j < 8 ^ fuel ∧ sumDigitsAux fuel (e * 8 ^ j) = e := by
    intro fuel; induction fuel with
    | zero => intro _ h; omega
    | succ f ih =>
      intro j hj; cases j with
      | zero =>
        by_cases he0 : e = 0
        · subst he0; simp [sumDigitsAux]
        · have hne : (e == 0) = false := Bool.eq_false_iff.mpr (by simpa using he0)
          have hd : e / 8 = 0 := Nat.div_eq_of_lt he
          have hm : e % 8 = e := Nat.mod_eq_of_lt he
          have hpow : 1 ≤ 8 ^ f := Nat.one_le_pow f 8 (by omega)
          refine ⟨by rw [pow_zero, mul_one, pow_succ']; nlinarith, ?_⟩
          simp [sumDigitsAux, hne, hm, hd, hz]
      | succ j' =>
        obtain ⟨hlt, hsd⟩ := ih j' (by omega)
        by_cases he0 : e = 0
        · subst he0; simp [sumDigitsAux]
        · have hmul_ne : e * 8 ^ (j' + 1) ≠ 0 := by positivity
          have hbeq : (e * 8 ^ (j' + 1) == 0) = false := Bool.eq_false_iff.mpr (by simpa using hmul_ne)
          have hrew : e * 8 ^ (j' + 1) = (e * 8 ^ j') * 8 := by rw [pow_succ]; ring
          refine ⟨by rw [hrew, pow_succ]; omega, ?_⟩
          simp only [sumDigitsAux, hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [hrew, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega), zero_add, hsd]
  exact go 16 j hj

private lemma evalMonom_mul_pow8 (v : ℕ → ℝ) {e j : ℕ} (he : e < 8) (hj : j < 16) :
    evalMonom v (e * 8 ^ j) = (v j) ^ e := by
  have hz : ∀ k idx, evalMonomAux v k idx 0 = 1 := fun k idx => by cases k <;> rfl
  have go : ∀ (fuel idx j : ℕ), j < fuel → evalMonomAux v fuel idx (e * 8 ^ j) = (v (idx + j)) ^ e := by
    intro fuel; induction fuel with
    | zero => intro _ _ h; omega
    | succ f ih =>
      intro idx j hj; cases j with
      | zero =>
        by_cases he0 : e = 0
        · subst he0; simp [evalMonomAux]
        · have hne : (e == 0) = false := Bool.eq_false_iff.mpr (by simpa using he0)
          have hd : e / 8 = 0 := Nat.div_eq_of_lt he
          have hm : e % 8 = e := Nat.mod_eq_of_lt he
          simp [evalMonomAux, hne, hm, hd, hz]
      | succ j' =>
        by_cases he0 : e = 0
        · subst he0; simp [evalMonomAux]
        · have hmul_ne : e * 8 ^ (j' + 1) ≠ 0 := by positivity
          have hbeq : (e * 8 ^ (j' + 1) == 0) = false := Bool.eq_false_iff.mpr (by simpa using hmul_ne)
          have hrew : e * 8 ^ (j' + 1) = (e * 8 ^ j') * 8 := by rw [pow_succ]; ring
          simp only [evalMonomAux, hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [hrew, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega), pow_zero, one_mul,
              ih (idx + 1) j' (by omega)]
          congr 2; omega
  simpa [evalMonom] using go 16 0 j hj

private lemma remapMonomAux_spec (g : ℕ → ℕ) (hg : ∀ k < 16, g k < 16) (v : ℕ → ℝ) :
    ∀ (fuel idx n : ℕ), idx + fuel ≤ 16 → sumDigitsAux fuel n < 8 →
      remapMonomAux g fuel idx n < 8 ^ 16 ∧
      sumDigits (remapMonomAux g fuel idx n) = sumDigitsAux fuel n ∧
      evalMonom v (remapMonomAux g fuel idx n) = evalMonomAux (fun k => v (g k)) fuel idx n := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _; simp [remapMonomAux, sumDigits, sumDigitsAux, evalMonom, evalMonomAux]
  | succ f ih =>
    intro idx n hbound hsd
    by_cases hn0 : n = 0
    · subst hn0; simp [remapMonomAux, sumDigits, sumDigitsAux, evalMonom, evalMonomAux]
    · have hbeq : (n == 0) = false := Bool.eq_false_iff.mpr (by simpa using hn0)
      simp only [sumDigitsAux, hbeq, Bool.false_eq_true, ↓reduceIte] at hsd ⊢
      simp only [remapMonomAux, evalMonomAux, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hmod : n % 8 < 8 := Nat.mod_lt n (by omega)
      have hgk : g idx < 16 := hg idx (by omega)
      obtain ⟨hlt1, hsd1⟩ := sumDigits_mul_pow8 hmod hgk
      obtain ⟨hlt2, hsd2, hev2⟩ := ih (idx + 1) (n / 8) (by omega) (by omega)
      obtain ⟨hlt_sum, hsd_sum⟩ := sumDigitsAux_add 16 _ _ hlt1 hlt2 (by unfold sumDigits at hsd1 hsd2; omega)
      refine ⟨hlt_sum, by unfold sumDigits; rw [hsd_sum]; unfold sumDigits at hsd1 hsd2; omega, ?_⟩
      rw [evalMonom_add v hlt1 hlt2 (by omega), evalMonom_mul_pow8 v hmod hgk, hev2]

lemma permIdx5_lt (σ : Equiv.Perm (Fin 5)) {k : ℕ} (hk : k < 15) : permIdx5 σ k < 15 := by
  have h1 : ∀ a b : Fin 5, a ≠ b → edgeVar a.val b.val < 15 := by decide
  have hinj : ∀ a b : Fin 5, a ≠ b → σ a ≠ σ b := fun a b h => σ.injective.ne h
  unfold permIdx5 varMap5
  match k with
  | 0 => exact Nat.lt_trans (σ 0).isLt (by omega)
  | 1 => exact Nat.lt_trans (σ 1).isLt (by omega)
  | 2 => exact Nat.lt_trans (σ 2).isLt (by omega)
  | 3 => exact Nat.lt_trans (σ 3).isLt (by omega)
  | 4 => exact Nat.lt_trans (σ 4).isLt (by omega)
  | 5 => simpa using h1 (σ 0) (σ 1) (hinj 0 1 (by decide))
  | 6 => simpa using h1 (σ 0) (σ 2) (hinj 0 2 (by decide))
  | 7 => simpa using h1 (σ 0) (σ 3) (hinj 0 3 (by decide))
  | 8 => simpa using h1 (σ 0) (σ 4) (hinj 0 4 (by decide))
  | 9 => simpa using h1 (σ 1) (σ 2) (hinj 1 2 (by decide))
  | 10 => simpa using h1 (σ 1) (σ 3) (hinj 1 3 (by decide))
  | 11 => simpa using h1 (σ 1) (σ 4) (hinj 1 4 (by decide))
  | 12 => simpa using h1 (σ 2) (σ 3) (hinj 2 3 (by decide))
  | 13 => simpa using h1 (σ 2) (σ 4) (hinj 2 4 (by decide))
  | 14 => simpa using h1 (σ 3) (σ 4) (hinj 3 4 (by decide))
  | k + 15 => omega

lemma permIdx5_lt16 (σ : Equiv.Perm (Fin 5)) {k : ℕ} (hk : k < 16) : permIdx5 σ k < 16 := by
  by_cases h15 : k < 15
  · exact Nat.lt_trans (permIdx5_lt σ h15) (by omega)
  · have : k = 15 := by omega
    subst this; simp [permIdx5, varMap5]

lemma permIdx5_comp (σ τ : Equiv.Perm (Fin 5)) (k : ℕ) :
    permIdx5 σ (permIdx5 τ k) = permIdx5 (σ * τ) k := by
  have hvert : ∀ (f : Fin 5 → Fin 5) (a : Fin 5),
      varMap5 (fun i => if h : i < 5 then (f ⟨i, h⟩).val else i) a.val = (f a).val := by
    intro f a; fin_cases a <;> rfl
  have hedge : ∀ (f : Fin 5 → Fin 5) (a b : Fin 5), a ≠ b →
      varMap5 (fun i => if h : i < 5 then (f ⟨i, h⟩).val else i) (edgeVar a.val b.val) =
      edgeVar (f a).val (f b).val := by
    intro f a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | (simp [edgeVar, varMap5]; done) | (simp [edgeVar, varMap5]; rw [min_comm, max_comm])
  unfold permIdx5
  match k with
  | 0 => simpa [varMap5] using hvert σ (τ 0)
  | 1 => simpa [varMap5] using hvert σ (τ 1)
  | 2 => simpa [varMap5] using hvert σ (τ 2)
  | 3 => simpa [varMap5] using hvert σ (τ 3)
  | 4 => simpa [varMap5] using hvert σ (τ 4)
  | 5 => simpa [varMap5] using hedge σ (τ 0) (τ 1) (τ.injective.ne (by decide))
  | 6 => simpa [varMap5] using hedge σ (τ 0) (τ 2) (τ.injective.ne (by decide))
  | 7 => simpa [varMap5] using hedge σ (τ 0) (τ 3) (τ.injective.ne (by decide))
  | 8 => simpa [varMap5] using hedge σ (τ 0) (τ 4) (τ.injective.ne (by decide))
  | 9 => simpa [varMap5] using hedge σ (τ 1) (τ 2) (τ.injective.ne (by decide))
  | 10 => simpa [varMap5] using hedge σ (τ 1) (τ 3) (τ.injective.ne (by decide))
  | 11 => simpa [varMap5] using hedge σ (τ 1) (τ 4) (τ.injective.ne (by decide))
  | 12 => simpa [varMap5] using hedge σ (τ 2) (τ 3) (τ.injective.ne (by decide))
  | 13 => simpa [varMap5] using hedge σ (τ 2) (τ 4) (τ.injective.ne (by decide))
  | 14 => simpa [varMap5] using hedge σ (τ 3) (τ 4) (τ.injective.ne (by decide))
  | k + 15 => simp [varMap5]

lemma evalMonom_remapMonom_perm (σ : Equiv.Perm (Fin 5)) (v : ℕ → ℝ) {m : ℕ}
    (hsd : sumDigits m < 8) :
    evalMonom v (remapMonom (permIdx5 σ) m) = evalMonom (permVars σ v) m :=
  (remapMonomAux_spec (permIdx5 σ) (fun _ hk => permIdx5_lt16 σ hk) v 16 0 m (by omega) hsd).2.2

/-- Exact `S_5` orbit average of a monomial at `v : ℕ → ℝ`. -/
noncomputable def avgOrbit (m : ℕ) (v : ℕ → ℝ) : ℝ :=
  (1 / 120 : ℝ) * ∑ τ : Equiv.Perm (Fin 5), evalMonom (permVars τ v) m

noncomputable def avgOrbitPoly (p : SPoly) (v : ℕ → ℝ) : ℝ :=
  (1 / 120 : ℝ) * ∑ τ : Equiv.Perm (Fin 5), evalPoly (permVars τ v) p

noncomputable def avgOrbitBPoly (bs : BPoly) (v : ℕ → ℝ) : ℝ :=
  (1 / 120 : ℝ) * ∑ τ : Equiv.Perm (Fin 5), evalBPoly (permVars τ v) bs

lemma avgOrbit_remapMonom (σ : Equiv.Perm (Fin 5)) (v : ℕ → ℝ) {m : ℕ} (hsd : sumDigits m < 8) :
    avgOrbit (remapMonom (permIdx5 σ) m) v = avgOrbit m v := by
  unfold avgOrbit; apply congrArg ((1 / 120 : ℝ) * ·)
  have hterm : ∀ τ : Equiv.Perm (Fin 5),
      evalMonom (permVars τ v) (remapMonom (permIdx5 σ) m) = evalMonom (permVars (τ * σ) v) m := by
    intro τ; rw [evalMonom_remapMonom_perm σ (permVars τ v) hsd]
    congr 1; funext k; simp [permVars, permIdx5_comp]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => evalMonom (permVars τ v) m)

lemma avgOrbit_nonneg {v : ℕ → ℝ} (hv0 : ∀ k, 0 ≤ v k) (m : ℕ) : 0 ≤ avgOrbit m v := by
  unfold avgOrbit; apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun τ _ => evalMonom_nonneg (fun k => hv0 _) m)

lemma avgOrbit_le_one {v : ℕ → ℝ} (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) (m : ℕ) :
    avgOrbit m v ≤ 1 := by
  unfold avgOrbit
  have hsum : ∑ τ : Equiv.Perm (Fin 5), evalMonom (permVars τ v) m ≤
      ∑ _τ : Equiv.Perm (Fin 5), (1 : ℝ) :=
    Finset.sum_le_sum (fun τ _ => evalMonom_le_one (fun k => hv0 _) (fun k => hv1 _) m)
  have hcard : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) = 120 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard] at hsum
  linarith

lemma avgOrbit_zero (v : ℕ → ℝ) : avgOrbit 0 v = 1 := by
  unfold avgOrbit
  have hcard : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) = 120 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  simp [evalMonom_zero, hcard]

lemma avgOrbitPoly_cons (m : ℕ) (c : ℤ) (rest : SPoly) (v : ℕ → ℝ) :
    avgOrbitPoly ((m, c) :: rest) v = (c : ℝ) * avgOrbit m v + avgOrbitPoly rest v := by
  unfold avgOrbitPoly avgOrbit
  simp only [evalPoly, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

lemma avgOrbitPoly_mergeAdd (p q : SPoly) (v : ℕ → ℝ) :
    avgOrbitPoly (mergeAdd p q) v = avgOrbitPoly p v + avgOrbitPoly q v := by
  unfold avgOrbitPoly; simp only [evalPoly_mergeAdd, Finset.sum_add_distrib]; ring

/-- Concrete 5-tuple permutation representation `(p0, p1, p2, p3, p4)` for fast kernel reduction. -/
abbrev P5 := ℕ × ℕ × ℕ × ℕ × ℕ

def p5At (p : P5) : ℕ → ℕ
  | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2.1 | 4 => p.2.2.2.2 | k => k

def isValidP5 (p : P5) : Bool :=
  let (a, b, c, d, e) := p
  a < 5 && b < 5 && c < 5 && d < 5 && e < 5 &&
  a != b && a != c && a != d && a != e &&
  b != c && b != d && b != e && c != d && c != e && d != e

def compP5 (a q : P5) : P5 :=
  (p5At a q.1, p5At a q.2.1, p5At a q.2.2.1, p5At a q.2.2.2.1, p5At a q.2.2.2.2)

def posInP5 (p : P5) (v : ℕ) : ℕ :=
  if v == p.1 then 0 else if v == p.2.1 then 1 else if v == p.2.2.1 then 2
  else if v == p.2.2.2.1 then 3 else 4

def invP5 (p : P5) : P5 :=
  (posInP5 p 0, posInP5 p 1, posInP5 p 2, posInP5 p 3, posInP5 p 4)

lemma validP5_to_perm {p : P5} (hp : isValidP5 p = true) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ k, varMap5 (p5At p) k = permIdx5 σ k := by
  have hlt : ∀ i : Fin 5, p5At p i.val < 5 := by
    rcases p with ⟨a, b, c, d, e⟩
    simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
    intro i; fin_cases i <;> simp [p5At] <;> omega
  let f : Fin 5 → Fin 5 := fun i => ⟨p5At p i.val, hlt i⟩
  have hinj : Function.Injective f := by
    rcases p with ⟨a, b, c, d, e⟩
    simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
    intro i j hij
    have hval : p5At (a, b, c, d, e) i.val = p5At (a, b, c, d, e) j.val := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [p5At] at hval ⊢ <;> omega
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨σ, fun k => ?_⟩
  have h0 : (σ 0).val = p5At p 0 := rfl
  have h1 : (σ 1).val = p5At p 1 := rfl
  have h2 : (σ 2).val = p5At p 2 := rfl
  have h3 : (σ 3).val = p5At p 3 := rfl
  have h4 : (σ 4).val = p5At p 4 := rfl
  unfold permIdx5
  match k with
  | 0 => simp [varMap5, h0] | 1 => simp [varMap5, h1] | 2 => simp [varMap5, h2]
  | 3 => simp [varMap5, h3] | 4 => simp [varMap5, h4]
  | 5 => simp [varMap5, h0, h1] | 6 => simp [varMap5, h0, h2]
  | 7 => simp [varMap5, h0, h3] | 8 => simp [varMap5, h0, h4]
  | 9 => simp [varMap5, h1, h2] | 10 => simp [varMap5, h1, h3]
  | 11 => simp [varMap5, h1, h4] | 12 => simp [varMap5, h2, h3]
  | 13 => simp [varMap5, h2, h4] | 14 => simp [varMap5, h3, h4]
  | k + 15 => simp [varMap5]

/-- 9-comparator sorting network on 5 vertex signatures `(s0, s1, s2, s3, s4)`. -/
def sort5Net (sig : ℕ → ℕ) : P5 :=
  let s01 := fun (p : P5) => if sig p.2.1 < sig p.1 then (p.2.1, p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) else p
  let s23 := fun (p : P5) => if sig p.2.2.2.1 < sig p.2.2.1 then (p.1, p.2.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2) else p
  let s02 := fun (p : P5) => if sig p.2.2.1 < sig p.1 then (p.2.2.1, p.2.1, p.1, p.2.2.2.1, p.2.2.2.2) else p
  let s13 := fun (p : P5) => if sig p.2.2.2.1 < sig p.2.1 then (p.1, p.2.2.2.1, p.2.2.1, p.2.1, p.2.2.2.2) else p
  let s12 := fun (p : P5) => if sig p.2.2.1 < sig p.2.1 then (p.1, p.2.2.1, p.2.1, p.2.2.2.1, p.2.2.2.2) else p
  let s34 := fun (p : P5) => if sig p.2.2.2.2 < sig p.2.2.2.1 then (p.1, p.2.1, p.2.2.1, p.2.2.2.2, p.2.2.2.1) else p
  s01 (s12 (s23 (s34 (s12 (s13 (s02 (s23 (s01 (0, 1, 2, 3, 4)))))))))

private lemma isValidP5_sort5Net (sig : ℕ → ℕ) : isValidP5 (sort5Net sig) = true := by
  have h01 : ∀ p, isValidP5 p = true → isValidP5 (p.2.1, p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) = true := by
    rintro ⟨a, b, c, d, e⟩ h; simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h23 : ∀ p, isValidP5 p = true → isValidP5 (p.1, p.2.1, p.2.2.2.1, p.2.2.1, p.2.2.2.2) = true := by
    rintro ⟨a, b, c, d, e⟩ h; simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h02 : ∀ p, isValidP5 p = true → isValidP5 (p.2.2.1, p.2.1, p.1, p.2.2.2.1, p.2.2.2.2) = true := by
    rintro ⟨a, b, c, d, e⟩ h; simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h13 : ∀ p, isValidP5 p = true → isValidP5 (p.1, p.2.2.2.1, p.2.2.1, p.2.1, p.2.2.2.2) = true := by
    rintro ⟨a, b, c, d, e⟩ h; simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h12 : ∀ p, isValidP5 p = true → isValidP5 (p.1, p.2.2.1, p.2.1, p.2.2.2.1, p.2.2.2.2) = true := by
    rintro ⟨a, b, c, d, e⟩ h; simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have h34 : ∀ p, isValidP5 p = true → isValidP5 (p.1, p.2.1, p.2.2.1, p.2.2.2.2, p.2.2.2.1) = true := by
    rintro ⟨a, b, c, d, e⟩ h; simp only [isValidP5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h ⊢; omega
  have step : ∀ (c : Prop) [Decidable c] (p q : P5), isValidP5 p = true →
      (isValidP5 p = true → isValidP5 q = true) → isValidP5 (if c then q else p) = true := by
    intro c _ p q hp hq; split_ifs; exact hq hp; exact hp
  unfold sort5Net; dsimp only
  have hinit : isValidP5 (0, 1, 2, 3, 4) = true := by decide
  refine step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _
    (step _ _ _ (step _ _ _ hinit (h01 _)) (h23 _)) (h02 _)) (h13 _)) (h12 _)) (h34 _)) (h23 _)) (h12 _)) (h01 _)

def permsOf2 (x y : ℕ) : List (ℕ × ℕ) := [(x, y), (y, x)]
def permsOf3 (x y z : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)]
def permsOf4 (a b c d : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (permsOf3 b c d).map (fun (x, y, z) => (a, x, y, z)) ++
  (permsOf3 a c d).map (fun (x, y, z) => (b, x, y, z)) ++
  (permsOf3 a b d).map (fun (x, y, z) => (c, x, y, z)) ++
  (permsOf3 a b c).map (fun (x, y, z) => (d, x, y, z))

def patPerms5 (b01 b12 b23 b34 : Bool) : List P5 :=
  match b01, b12, b23, b34 with
  | false, false, false, false => [(0, 1, 2, 3, 4)]
  | true,  false, false, false => [(0, 1, 2, 3, 4), (1, 0, 2, 3, 4)]
  | false, true,  false, false => [(0, 1, 2, 3, 4), (0, 2, 1, 3, 4)]
  | false, false, true,  false => [(0, 1, 2, 3, 4), (0, 1, 3, 2, 4)]
  | false, false, false, true  => [(0, 1, 2, 3, 4), (0, 1, 2, 4, 3)]
  | true,  false, true,  false => (permsOf2 0 1).flatMap (fun (a, b) => (permsOf2 2 3).map (fun (c, d) => (a, b, c, d, 4)))
  | true,  false, false, true  => (permsOf2 0 1).flatMap (fun (a, b) => (permsOf2 3 4).map (fun (d, e) => (a, b, 2, d, e)))
  | false, true,  false, true  => (permsOf2 1 2).flatMap (fun (b, c) => (permsOf2 3 4).map (fun (d, e) => (0, b, c, d, e)))
  | true,  true,  false, false => (permsOf3 0 1 2).map (fun (a, b, c) => (a, b, c, 3, 4))
  | false, true,  true,  false => (permsOf3 1 2 3).map (fun (b, c, d) => (0, b, c, d, 4))
  | false, false, true,  true  => (permsOf3 2 3 4).map (fun (c, d, e) => (0, 1, c, d, e))
  | true,  true,  false, true  => (permsOf3 0 1 2).flatMap (fun (a, b, c) => (permsOf2 3 4).map (fun (d, e) => (a, b, c, d, e)))
  | true,  false, true,  true  => (permsOf2 0 1).flatMap (fun (a, b) => (permsOf3 2 3 4).map (fun (c, d, e) => (a, b, c, d, e)))
  | true,  true,  true,  false => (permsOf4 0 1 2 3).map (fun (a, b, c, d) => (a, b, c, d, 4))
  | false, true,  true,  true  => (permsOf4 1 2 3 4).map (fun (b, c, d, e) => (0, b, c, d, e))
  | true,  true,  true,  true  =>
    (permsOf4 1 2 3 4).map (fun (b, c, d, e) => (0, b, c, d, e)) ++
    (permsOf4 0 2 3 4).map (fun (b, c, d, e) => (1, b, c, d, e)) ++
    (permsOf4 0 1 3 4).map (fun (b, c, d, e) => (2, b, c, d, e)) ++
    (permsOf4 0 1 2 4).map (fun (b, c, d, e) => (3, b, c, d, e)) ++
    (permsOf4 0 1 2 3).map (fun (b, c, d, e) => (4, b, c, d, e))

set_option maxRecDepth 8000 in
private lemma patPerms5_valid :
    ∀ b01 b12 b23 b34 : Bool,
      patPerms5 b01 b12 b23 b34 ≠ [] ∧ ∀ q ∈ patPerms5 b01 b12 b23 b34, isValidP5 q = true := by
  decide

private lemma isValidP5_comp_inv {a q : P5} (ha : isValidP5 a = true) (hq : isValidP5 q = true) :
    isValidP5 (invP5 (compP5 a q)) = true := by
  obtain ⟨σa, hσa⟩ := validP5_to_perm ha
  obtain ⟨σq, hσq⟩ := validP5_to_perm hq
  let τ : Equiv.Perm (Fin 5) := σa * σq
  have ha_at : ∀ i : Fin 5, p5At a i.val = (σa i).val := fun i => by
    have := hσa i.val; fin_cases i <;> simpa [varMap5, permIdx5] using this
  have hq0 : q.1 = (σq 0).val := by simpa [varMap5, permIdx5, p5At] using hσq 0
  have hq1 : q.2.1 = (σq 1).val := by simpa [varMap5, permIdx5, p5At] using hσq 1
  have hq2 : q.2.2.1 = (σq 2).val := by simpa [varMap5, permIdx5, p5At] using hσq 2
  have hq3 : q.2.2.2.1 = (σq 3).val := by simpa [varMap5, permIdx5, p5At] using hσq 3
  have hq4 : q.2.2.2.2 = (σq 4).val := by simpa [varMap5, permIdx5, p5At] using hσq 4
  have hc : ∀ i : Fin 5, p5At (compP5 a q) i.val = (τ i).val := fun i => by
    fin_cases i
    · change p5At a q.1 = (σa (σq 0)).val; rw [hq0, ha_at (σq 0)]
    · change p5At a q.2.1 = (σa (σq 1)).val; rw [hq1, ha_at (σq 1)]
    · change p5At a q.2.2.1 = (σa (σq 2)).val; rw [hq2, ha_at (σq 2)]
    · change p5At a q.2.2.2.1 = (σa (σq 3)).val; rw [hq3, ha_at (σq 3)]
    · change p5At a q.2.2.2.2 = (σa (σq 4)).val; rw [hq4, ha_at (σq 4)]
  have hinv : ∀ j : Fin 5, posInP5 (compP5 a q) j.val = (τ.symm j).val := by
    intro j
    have h0 : (compP5 a q).1 = (τ 0).val := hc 0
    have h1 : (compP5 a q).2.1 = (τ 1).val := hc 1
    have h2 : (compP5 a q).2.2.1 = (τ 2).val := hc 2
    have h3 : (compP5 a q).2.2.2.1 = (τ 3).val := hc 3
    generalize hk : τ.symm j = k
    have hkj : (τ k).val = j.val := by rw [← hk]; exact congrArg Fin.val (τ.apply_symm_apply j)
    have hne : ∀ x y : Fin 5, x ≠ y → (τ x).val ≠ (τ y).val := fun x y h heq =>
      h (τ.injective (Fin.ext heq))
    unfold posInP5; rw [h0, h1, h2, h3, ← hkj]
    fin_cases k
    · simp
    · simp [hne 1 0 (by decide)]
    · simp [hne 2 0 (by decide), hne 2 1 (by decide)]
    · simp [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
    · simp [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide)]
  have hi0 : posInP5 (compP5 a q) 0 = (τ.symm 0).val := hinv 0
  have hi1 : posInP5 (compP5 a q) 1 = (τ.symm 1).val := hinv 1
  have hi2 : posInP5 (compP5 a q) 2 = (τ.symm 2).val := hinv 2
  have hi3 : posInP5 (compP5 a q) 3 = (τ.symm 3).val := hinv 3
  have hi4 : posInP5 (compP5 a q) 4 = (τ.symm 4).val := hinv 4
  unfold invP5 isValidP5; dsimp only
  rw [hi0, hi1, hi2, hi3, hi4]
  have hl : ∀ j : Fin 5, (τ.symm j).val < 5 := fun j => (τ.symm j).isLt
  have hn : ∀ i j : Fin 5, i ≠ j → (τ.symm i).val ≠ (τ.symm j).val := fun i j h heq =>
    h (τ.symm.injective (Fin.ext heq))
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl 0, hl 1⟩, hl 2⟩, hl 3⟩, hl 4⟩,
    hn 0 1 (by decide)⟩, hn 0 2 (by decide)⟩, hn 0 3 (by decide)⟩, hn 0 4 (by decide)⟩,
    hn 1 2 (by decide)⟩, hn 1 3 (by decide)⟩, hn 1 4 (by decide)⟩,
    hn 2 3 (by decide)⟩, hn 2 4 (by decide)⟩, hn 3 4 (by decide)⟩

def unpackMonomAux : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, idx, n =>
    if n == 0 then []
    else
      let e := n % 8; let rest := unpackMonomAux fuel (idx + 1) (n / 8)
      if e == 0 then rest else (idx, e) :: rest

def unpackMonom (m : ℕ) : List (ℕ × ℕ) := unpackMonomAux 16 0 m

def pow8 : ℕ → ℕ
  | 0 => 1 | 1 => 8 | 2 => 64 | 3 => 512 | 4 => 4096 | 5 => 32768
  | 6 => 262144 | 7 => 2097152 | 8 => 16777216 | 9 => 134217728
  | 10 => 1073741824 | 11 => 8589934592 | 12 => 68719476736
  | 13 => 549755813888 | 14 => 4398046511104 | 15 => 35184372088832
  | k => 8 ^ k

private lemma pow8_eq (k : ℕ) : pow8 k = 8 ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | k + 16 => rfl

def remapNZ (g : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, e) :: rest => e * pow8 (g k) + remapNZ g rest

private lemma remapNZ_unpack_eq (g : ℕ → ℕ) :
    ∀ (fuel idx n : ℕ), remapNZ g (unpackMonomAux fuel idx n) = remapMonomAux g fuel idx n := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro idx n; unfold unpackMonomAux remapMonomAux; dsimp only
    split_ifs with h0 he
    · rfl
    · have he0 : n % 8 = 0 := by simpa using he
      rw [he0, zero_mul, zero_add, ih]
    · simp only [remapNZ, pow8_eq, ih]

def vertSigAux (v : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, e) :: rest =>
    let add :=
      if k == v then e * 8
      else match k with
        | 5  => if v == 0 || v == 1 then e else 0 | 6  => if v == 0 || v == 2 then e else 0
        | 7  => if v == 0 || v == 3 then e else 0 | 8  => if v == 0 || v == 4 then e else 0
        | 9  => if v == 1 || v == 2 then e else 0 | 10 => if v == 1 || v == 3 then e else 0
        | 11 => if v == 1 || v == 4 then e else 0 | 12 => if v == 2 || v == 3 then e else 0
        | 13 => if v == 2 || v == 4 then e else 0 | 14 => if v == 3 || v == 4 then e else 0
        | _  => 0
    add + vertSigAux v rest

def bestRemapAux (a : P5) (nz : List (ℕ × ℕ)) : ℕ → List P5 → ℕ
  | best, [] => best
  | best, q :: rest =>
    let p := invP5 (compP5 a q)
    let img := remapNZ (varMap5 (p5At p)) nz
    bestRemapAux a nz (if img < best then img else best) rest

/-- Fast vertex-signature canonicalizer (`≤ 3.87` avg perms/monomial, zero 120-perm scan). -/
def canonDirect (m : ℕ) : ℕ :=
  if m == 0 then 0
  else
    let nz := unpackMonom m
    let s0 := vertSigAux 0 nz; let s1 := vertSigAux 1 nz
    let s2 := vertSigAux 2 nz; let s3 := vertSigAux 3 nz; let s4 := vertSigAux 4 nz
    let sig := fun i => match i with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4
    let a := sort5Net sig
    let ps := patPerms5 (sig a.1 == sig a.2.1) (sig a.2.1 == sig a.2.2.1)
                        (sig a.2.2.1 == sig a.2.2.2.1) (sig a.2.2.2.1 == sig a.2.2.2.2)
    match ps with
    | [] => m
    | q0 :: rest =>
      let p0 := invP5 (compP5 a q0)
      bestRemapAux a nz (remapNZ (varMap5 (p5At p0)) nz) rest

lemma canonDirect_in_orbit (m : ℕ) :
    ∃ σ : Equiv.Perm (Fin 5), remapMonom (permIdx5 σ) m = canonDirect m := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨1, by simp [canonDirect, remapMonom, remapMonomAux]⟩
  · have hbeq : (m == 0) = false := Bool.eq_false_iff.mpr (by simpa using hm0)
    unfold canonDirect; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    set nz := unpackMonom m
    set s0 := vertSigAux 0 nz; set s1 := vertSigAux 1 nz
    set s2 := vertSigAux 2 nz; set s3 := vertSigAux 3 nz; set s4 := vertSigAux 4 nz
    let sig := fun i => match i with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4
    set a := sort5Net sig
    have ha : isValidP5 a = true := isValidP5_sort5Net sig
    obtain ⟨hne, hval⟩ := patPerms5_valid (sig a.1 == sig a.2.1) (sig a.2.1 == sig a.2.2.1)
      (sig a.2.2.1 == sig a.2.2.2.1) (sig a.2.2.2.1 == sig a.2.2.2.2)
    cases hps : patPerms5 (sig a.1 == sig a.2.1) (sig a.2.1 == sig a.2.2.1)
        (sig a.2.2.1 == sig a.2.2.2.1) (sig a.2.2.2.1 == sig a.2.2.2.2) with
    | nil => exact (hne hps).elim
    | cons q0 rest =>
      have hval' : ∀ q ∈ q0 :: rest, isValidP5 q = true := fun q hq => hval q (hps ▸ hq)
      have hgo : ∀ (b : ℕ) (qs : List P5),
          (∃ q, isValidP5 q = true ∧ remapNZ (varMap5 (p5At (invP5 (compP5 a q)))) nz = b) →
          (∀ q ∈ qs, isValidP5 q = true) →
          ∃ q, isValidP5 q = true ∧ remapNZ (varMap5 (p5At (invP5 (compP5 a q)))) nz = bestRemapAux a nz b qs := by
        intro b qs; induction qs generalizing b with
        | nil => intro hb _; exact hb
        | cons q r ih =>
          intro hb hqr; unfold bestRemapAux
          refine ih _ ?_ (fun x hx => hqr x (List.mem_cons_of_mem _ hx))
          split_ifs
          · exact ⟨q, hqr q (List.mem_cons_self ..), rfl⟩
          · exact hb
      obtain ⟨q, hq, hqeq⟩ := hgo _ rest ⟨q0, hval' q0 (List.mem_cons_self ..), rfl⟩
        (fun x hx => hval' x (List.mem_cons_of_mem _ hx))
      obtain ⟨σ, hσ⟩ := validP5_to_perm (isValidP5_comp_inv ha hq)
      refine ⟨σ, ?_⟩
      dsimp only
      rw [← hqeq, show nz = unpackMonom m from rfl, unpackMonom, remapNZ_unpack_eq]
      have hfg : varMap5 (p5At (invP5 (compP5 a q))) = permIdx5 σ := funext hσ
      rw [hfg]; rfl

/-- Balanced bottom-up pairwise merge of sparse polynomials (`O(N log N)` instead of `O(N²)`). -/
def mergePairs : List SPoly → List SPoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => mergeAdd p q :: mergePairs rest

def mergeAllAux : ℕ → List SPoly → SPoly
  | 0, ps => ps.foldl mergeAdd []
  | fuel + 1, ps =>
    match ps with
    | [] => []
    | [p] => p
    | _ => mergeAllAux fuel (mergePairs ps)

private lemma avgOrbitPoly_foldl_mergeAdd (v : ℕ → ℝ) :
    ∀ (ps : List SPoly) (acc : SPoly),
      avgOrbitPoly (ps.foldl mergeAdd acc) v = avgOrbitPoly acc v + (ps.map (fun p => avgOrbitPoly p v)).sum
  | [], acc => by simp
  | p :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [avgOrbitPoly_foldl_mergeAdd v rest (mergeAdd acc p), avgOrbitPoly_mergeAdd]; ring

private lemma avgOrbitPoly_mergePairs (v : ℕ → ℝ) :
    ∀ (ps : List SPoly),
      ((mergePairs ps).map (fun p => avgOrbitPoly p v)).sum = (ps.map (fun p => avgOrbitPoly p v)).sum
  | [] => rfl
  | [p] => rfl
  | p :: q :: rest => by
    simp only [mergePairs, List.map_cons, List.sum_cons, avgOrbitPoly_mergeAdd, avgOrbitPoly_mergePairs v rest]; ring

lemma avgOrbitPoly_mergeAllAux (v : ℕ → ℝ) :
    ∀ (fuel : ℕ) (ps : List SPoly),
      avgOrbitPoly (mergeAllAux fuel ps) v = (ps.map (fun p => avgOrbitPoly p v)).sum
  | 0, ps => by simpa [mergeAllAux, avgOrbitPoly, evalPoly] using avgOrbitPoly_foldl_mergeAdd v ps []
  | fuel + 1, [] => by simp [mergeAllAux, avgOrbitPoly, evalPoly]
  | fuel + 1, [p] => by simp [mergeAllAux]
  | fuel + 1, p :: q :: rest => by
    change avgOrbitPoly (mergeAllAux fuel (mergePairs (p :: q :: rest))) v = _
    rw [avgOrbitPoly_mergeAllAux v fuel, avgOrbitPoly_mergePairs]

def canonSPoly (p : SPoly) : SPoly :=
  mergeAllAux 10 (p.map (fun t => [(canonDirect t.1, t.2)]))

def canonBPoly (bs : BPoly) : SPoly :=
  mergeAllAux 8 (bs.map canonSPoly)

lemma avgOrbitPoly_canonSPoly (v : ℕ → ℝ) {d : ℕ} (hd : d < 8) :
    ∀ {p : SPoly}, BoundedPoly d p → avgOrbitPoly (canonSPoly p) v = avgOrbitPoly p v := by
  intro p hp
  unfold canonSPoly
  rw [avgOrbitPoly_mergeAllAux]
  induction p with
  | nil => simp [avgOrbitPoly, evalPoly]
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    have hm := hp (m, c) (List.mem_cons_self ..); dsimp only at hm
    have hrest : BoundedPoly d rest := fun u hu => hp u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, List.sum_cons, avgOrbitPoly_cons]
    rw [ih hrest]
    obtain ⟨σ, hσ⟩ := canonDirect_in_orbit m
    have horb : avgOrbit (canonDirect m) v = avgOrbit m v := by
      rw [← hσ]; exact avgOrbit_remapMonom σ v (by omega)
    simp [avgOrbitPoly, evalPoly, horb]

lemma avgOrbitBPoly_canonBPoly (v : ℕ → ℝ) {d : ℕ} (hd : d < 8) :
    ∀ {bs : BPoly}, (∀ p ∈ bs, BoundedPoly d p) →
      avgOrbitPoly (canonBPoly bs) v = avgOrbitBPoly bs v := by
  intro bs hbs
  unfold canonBPoly
  rw [avgOrbitPoly_mergeAllAux]
  induction bs with
  | nil => simp [avgOrbitBPoly, evalBPoly]
  | cons p rest ih =>
    have hp := hbs p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, BoundedPoly d q := fun q hq => hbs q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons]
    rw [avgOrbitPoly_canonSPoly v hd hp, ih hrest]
    unfold avgOrbitPoly avgOrbitBPoly evalBPoly
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]; ring

/-- Exact L1-slack check on canonical orbit polynomial: `c0_rem ≥ ∑_{m≠0, c<0} (-c)`. -/
def constCoeff : SPoly → ℤ
  | [] => 0
  | (m, c) :: rest => (if m == 0 then c else 0) + constCoeff rest

def negL1Rest : SPoly → ℤ
  | [] => 0
  | (m, c) :: rest => (if m != 0 && decide (c < 0) then -c else 0) + negL1Rest rest

lemma avgOrbitPoly_ge_l1_slack {v : ℕ → ℝ} (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) :
    ∀ (p : SPoly), ((constCoeff p - negL1Rest p : ℤ) : ℝ) ≤ avgOrbitPoly p v
  | [] => by simp [constCoeff, negL1Rest, avgOrbitPoly, evalPoly]
  | (m, c) :: rest => by
    have ih := avgOrbitPoly_ge_l1_slack hv0 hv1 rest
    rw [avgOrbitPoly_cons]
    simp only [constCoeff, negL1Rest, Int.cast_sub, Int.cast_add] at ih ⊢
    by_cases hm0 : m = 0
    · subst hm0; simp [avgOrbit_zero]; linarith
    · have hne : (m == 0) = false := Bool.eq_false_iff.mpr (by simpa using hm0)
      have hbne : (m != 0) = true := by simp [hm0]
      simp only [hne, hbne, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
      have h0 := avgOrbit_nonneg hv0 m; have h1 := avgOrbit_le_one hv0 hv1 m
      by_cases hc : c < 0
      · have hcd : decide (c < 0) = true := decide_eq_true hc
        simp only [hcd, ↓reduceIte, Int.cast_neg, Int.cast_zero]
        have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast hc.le
        have hterm : (c : ℝ) ≤ (c : ℝ) * avgOrbit m v := by nlinarith only [h0, h1, hcR]
        linarith only [hterm, ih]
      · have hcd : decide (c < 0) = false := decide_eq_false hc
        simp only [hcd, Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
        have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (not_lt.mp hc)
        have hterm : 0 ≤ (c : ℝ) * avgOrbit m v := mul_nonneg hcR h0
        linarith only [hterm, ih]

end S5OrbitCanon

/-! ### 3. Type `S` 25 Linear Forms & 46-`g`-Group / 112-Square Exact Certificate Tables -/

section TypeSCertData

def cM0 : SPoly := [(1, 1)]
def cM1 : SPoly := [(8, 1)]
def cM2 : SPoly := [(64, 1)]
def cM3 : SPoly := [(512, 1)]
def cM4 : SPoly := [(4096, 1)]
def cX01 : SPoly := [(32768, 1)]
def cX02 : SPoly := [(262144, 1)]
def cX03 : SPoly := [(2097152, 1)]
def cX04 : SPoly := [(16777216, 1)]
def cX12 : SPoly := [(134217728, 1)]
def cX13 : SPoly := [(1073741824, 1)]
def cX14 : SPoly := [(8589934592, 1)]
def cX23 : SPoly := [(68719476736, 1)]
def cX24 : SPoly := [(549755813888, 1)]
def cX34 : SPoly := [(4398046511104, 1)]

def cS0 : SPoly := [(0, 1), (1, -1), (32768, -1), (262144, -1), (2097152, -1), (16777216, -1)]
def cS1 : SPoly := [(0, 1), (8, -1), (32768, -1), (134217728, -1), (1073741824, -1), (8589934592, -1)]
def cS2 : SPoly := [(0, 1), (64, -1), (262144, -1), (134217728, -1), (68719476736, -1), (549755813888, -1)]
def cS3 : SPoly := [(0, 1), (512, -1), (2097152, -1), (1073741824, -1), (68719476736, -1), (4398046511104, -1)]
def cS4 : SPoly := [(0, 1), (4096, -1), (16777216, -1), (8589934592, -1), (549755813888, -1), (4398046511104, -1)]

def cQ0 : SPoly := [(1, -2), (8, 1), (64, 1), (512, 1), (4096, 1)]
def cQ1 : SPoly := [(1, 1), (8, -2), (64, 1), (512, 1), (4096, 1)]
def cQ2 : SPoly := [(1, 1), (8, 1), (64, -2), (512, 1), (4096, 1)]
def cQ3 : SPoly := [(1, 1), (8, 1), (64, 1), (512, -2), (4096, 1)]
def cQ4 : SPoly := [(1, 1), (8, 1), (64, 1), (512, 1), (4096, -2)]
def cSumM : SPoly := [(1, 1), (8, 1), (64, 1), (512, 1), (4096, 1)]

def bOne : BPoly := ofSPoly [(0, 1)]

def mulListB (fs : List SPoly) : BPoly :=
  fs.foldr mulSPolyBPoly bOne

def addListB (bs : List BPoly) : BPoly :=
  bs.foldl addBPoly emptyBPoly

def certS_sq_0 : List (ℤ × SPoly) := [
  (20536, [(0, 200000), (1, -74655), (8, -74655), (64, -74655), (512, -74655), (4096, -74655), (32768, -110678), (262144, -110678), (2097152, -110678), (16777216, -110678), (134217728, -110678), (1073741824, -110678), (8589934592, -110678), (68719476736, -110678), (549755813888, -110678), (4398046511104, -110678)])]
def certS_sq_1 : List (ℤ × SPoly) := [
  (20025, [(8, 158155), (64, -32555), (512, -20121), (4096, -105479), (32768, 115148), (262144, -23702), (2097152, -14650), (16777216, -76796), (134217728, 181984), (1073741824, 200000), (8589934592, 76324), (68719476736, -76324), (549755813888, -200000), (4398046511104, -181984)]),
  (21601, [(8, 19755), (64, -157789), (512, 73789), (4096, 64245), (32768, 14383), (262144, -114882), (2097152, 53724), (16777216, 46775), (134217728, -200000), (1073741824, 135538), (8589934592, 121710), (68719476736, -121710), (549755813888, -135538), (4398046511104, 200000)]),
  (28606, [(8, 44024), (64, -14146), (512, -123887), (4096, 94009), (32768, 32053), (262144, -10300), (2097152, -90199), (16777216, 68446), (134217728, 43291), (1073741824, -115715), (8589934592, 200000), (68719476736, -200000), (549755813888, 115715), (4398046511104, -43291)]),
  (16420, [(0, 200000), (1, -142088), (8, -102424), (64, -102424), (512, -102424), (4096, -102424), (32768, -175296), (262144, -175296), (2097152, -175296), (16777216, -175296), (134217728, -58490), (1073741824, -58490), (8589934592, -58490), (68719476736, -58490), (549755813888, -58490), (4398046511104, -58490)])]
def certS_sq_2 : List (ℤ × SPoly) := [
  (22698, [(0, 117687), (1, -154568), (8, -154568), (64, -124283), (512, -124283), (4096, -124283), (32768, -26542), (262144, -115024), (2097152, -115024), (16777216, -115024), (134217728, -115024), (1073741824, -115024), (8589934592, -115024), (68719476736, 200000), (549755813888, 200000), (4398046511104, 200000)]),
  (18710, [(64, 52476), (512, 20993), (4096, -73470), (262144, 75177), (2097152, 30074), (16777216, -105251), (134217728, 75177), (1073741824, 30074), (8589934592, -105251), (68719476736, 200000), (549755813888, -57148), (4398046511104, -142852)]),
  (18327, [(64, -55104), (512, 73470), (4096, -18365), (262144, -78941), (2097152, 105251), (16777216, -26310), (134217728, -78941), (1073741824, 105251), (8589934592, -26310), (68719476736, 49995), (549755813888, -200000), (4398046511104, 150005)])]
def certS_sq_3 : List (ℤ × SPoly) := [
  (433997, [(0, 76913), (1, 7825), (8, 7825), (64, 7825), (512, -80883), (4096, -80883), (32768, 18344), (262144, 18344), (2097152, -69017), (16777216, -69017), (134217728, 18344), (1073741824, -69017), (8589934592, -69017), (68719476736, -69017), (549755813888, -69017), (4398046511104, -200000)]),
  (976, [(1, 97), (8, 10070), (64, -10167), (32768, -200000), (262144, 198098), (2097152, -1375), (16777216, -1375), (134217728, 1902), (1073741824, -143242), (8589934592, -143242), (68719476736, 144617), (549755813888, 144617)]),
  (1289, [(1, 10167), (8, -5156), (64, -5011), (32768, -98567), (262144, -101433), (2097152, -144617), (16777216, -144617), (134217728, 200000), (1073741824, 73345), (8589934592, 73345), (68719476736, 71272), (549755813888, 71272)])]
def certS_sq_4 : List (ℤ × SPoly) := [
  (11207, [(0, -122265), (1, -10465), (8, 42157), (64, 58424), (512, 66607), (4096, 66607), (32768, 110413), (262144, 200000), (2097152, 76410), (16777216, 76410), (134217728, 171478), (1073741824, 101119), (8589934592, 101119), (68719476736, -3859), (549755813888, -3859), (4398046511104, -82048)]),
  (2869, [(0, -34719), (1, -58966), (8, -109725), (64, -39982), (512, 80990), (4096, 80990), (32768, -56144), (262144, 142948), (2097152, -101862), (16777216, -101862), (134217728, -117092), (1073741824, 107079), (8589934592, 107079), (68719476736, 88203), (549755813888, 88203), (4398046511104, 200000)]),
  (637, [(0, 25566), (1, 106980), (8, 49121), (64, 18715), (512, 42771), (4096, 42771), (32768, 200000), (262144, 22417), (2097152, -97541), (16777216, -97541), (134217728, -29309), (1073741824, -73357), (8589934592, -73357), (68719476736, 98838), (549755813888, 98838), (4398046511104, -52993)]),
  (1, [(512, -26286), (4096, 26286), (2097152, 31064), (16777216, -31064), (1073741824, -103728), (8589934592, 103728), (68719476736, -200000), (549755813888, 200000)])]
def certS_sq_5 : List (ℤ × SPoly) := [
  (66624, [(0, -54078), (1, 11336), (8, 11336), (64, -115141), (512, -115141), (4096, 129389), (32768, -49450), (262144, -154481), (2097152, -154481), (16777216, 97562), (134217728, -154481), (1073741824, -154481), (8589934592, 97562), (68719476736, -200000), (549755813888, 39794), (4398046511104, 39794)]),
  (2940, [(0, 200000), (1, -58492), (8, -58492), (64, 3941), (512, 3941), (4096, -177261), (32768, -23241), (262144, -53407), (2097152, -53407), (16777216, -149869), (134217728, -53407), (1073741824, -53407), (8589934592, -149869), (68719476736, -93457), (549755813888, 155631), (4398046511104, 155631)]),
  (2422, [(64, 123642), (512, -123642), (262144, -46748), (2097152, 46748), (134217728, -46748), (1073741824, 46748), (549755813888, 200000), (4398046511104, -200000)]),
  (1411, [(262144, -200000), (2097152, 200000), (134217728, 200000), (1073741824, -200000)]),
  (1943, [(0, -38464), (1, -63827), (8, -63827), (64, -79381), (512, -79381), (4096, -1323), (32768, 58578), (262144, -21344), (2097152, -21344), (16777216, 25193), (134217728, -21344), (1073741824, -21344), (8589934592, 25193), (68719476736, 200000), (549755813888, 76019), (4398046511104, 76019)])]
def certS_sq_6 : List (ℤ × SPoly) := [
  (1176, [(0, -128222), (1, -52529), (8, 95483), (64, 8224), (512, 8224), (4096, 8224), (32768, 200000), (262144, 118663), (2097152, 118663), (16777216, 118663), (134217728, 148443), (1073741824, 148443), (8589934592, 148443), (68719476736, 108138), (549755813888, 108138), (4398046511104, 108138)]),
  (573, [(0, -47464), (1, 69357), (8, 200000), (64, -17595), (512, -17595), (4096, -17595), (32768, 176047), (262144, -72379), (2097152, -72379), (16777216, -72379), (134217728, -68921), (1073741824, -68921), (8589934592, -68921), (68719476736, 443), (549755813888, 443), (4398046511104, 443)]),
  (226, [(0, -150840), (1, -200000), (8, 89590), (64, 66129), (512, 66129), (4096, 66129), (32768, -71848), (262144, 67911), (2097152, 67911), (16777216, 67911), (134217728, -95325), (1073741824, -95325), (8589934592, -95325), (68719476736, -22771), (549755813888, -22771), (4398046511104, -22771)]),
  (321, [(64, -66412), (512, 2690), (4096, 63722), (262144, 43754), (2097152, -1772), (16777216, -41982), (134217728, 200000), (1073741824, -8100), (8589934592, -191900), (68719476736, -15944), (549755813888, -673), (4398046511104, 16617)]),
  (410, [(64, 31147), (512, -66412), (4096, 35265), (262144, -20521), (2097152, 43754), (16777216, -23234), (134217728, -93800), (1073741824, 200000), (8589934592, -106200), (68719476736, -8824), (549755813888, 16617), (4398046511104, -7793)])]
def certS_sq_7 : List (ℤ × SPoly) := [
  (33427, [(0, -62200), (1, -11840), (8, -11840), (64, -66267), (512, 92064), (4096, 92064), (32768, -26164), (262144, -78929), (2097152, 80364), (16777216, 80364), (134217728, -78929), (1073741824, 80364), (8589934592, 80364), (68719476736, -16108), (549755813888, -16108), (4398046511104, 200000)]),
  (469, [(0, -173859), (1, -54478), (8, -54478), (64, -176214), (512, 23479), (4096, 23479), (32768, 200000), (262144, 164306), (2097152, 34433), (16777216, 34433), (134217728, 164306), (1073741824, 34433), (8589934592, 34433), (68719476736, 189051), (549755813888, 189051), (4398046511104, -9565)]),
  (376, [(1, -13088), (8, 13088), (262144, 11984), (2097152, -200000), (16777216, -200000), (134217728, -11984), (1073741824, 200000), (8589934592, 200000)]),
  (270, [(0, 20723), (1, -23979), (8, -23979), (64, 156894), (512, -35196), (4096, -35196), (32768, 200000), (262144, -204), (2097152, 81411), (16777216, 81411), (134217728, -204), (1073741824, 81411), (8589934592, 81411), (68719476736, -55814), (549755813888, -55814), (4398046511104, -25846)])]
def certS_sq_8 : List (ℤ × SPoly) := [
  (65741, [(64, -61065), (512, 51296), (4096, 9769), (262144, -200000), (2097152, 168004), (16777216, 31996), (134217728, -58346), (1073741824, 49011), (8589934592, 9334), (68719476736, 21708), (549755813888, 113982), (4398046511104, -135690)]),
  (74193, [(64, -22568), (512, -38496), (4096, 61065), (262144, -73917), (2097152, -126083), (16777216, 200000), (134217728, -21564), (1073741824, -36782), (8589934592, 58346), (68719476736, 135690), (549755813888, -85541), (4398046511104, -50149)]),
  (2539, [(0, 36893), (1, -22241), (8, 17984), (64, -19776), (512, -19776), (4096, -19776), (32768, -200000), (262144, 34911), (2097152, 34911), (16777216, 34911), (134217728, -84872), (1073741824, -84872), (8589934592, -84872), (68719476736, 71786), (549755813888, 71786), (4398046511104, 71786)])]
def certS_sq_9 : List (ℤ × SPoly) := [
  (89, [(64, -69620), (512, 45282), (4096, 24339), (262144, -21402), (2097152, 13920), (16777216, 7482), (134217728, -128846), (1073741824, 83802), (8589934592, 45044), (68719476736, 69919), (549755813888, 130081), (4398046511104, -200000)]),
  (81, [(64, 12690), (512, 56931), (4096, -69620), (262144, 3901), (2097152, 17502), (16777216, -21402), (134217728, 23484), (1073741824, 105362), (8589934592, -128846), (68719476736, -200000), (549755813888, 163547), (4398046511104, 36453)]),
  (75, [(0, 35043), (1, -200000), (8, 112818), (64, 37477), (512, 37477), (4096, 37477), (32768, 150085), (262144, 10273), (2097152, 10273), (16777216, 10273), (134217728, -46763), (1073741824, -46763), (8589934592, -46763), (68719476736, -24499), (549755813888, -24499), (4398046511104, -24499)]),
  (14, [(64, -8763), (512, 64385), (4096, -55622), (262144, 27220), (2097152, -200000), (16777216, 172780), (134217728, -10604), (1073741824, 77914), (8589934592, -67310), (68719476736, 44236), (549755813888, -51205), (4398046511104, 6969)]),
  (17, [(64, 64385), (512, -25141), (4096, -39244), (262144, -200000), (2097152, 78095), (16777216, 121905), (134217728, 77914), (1073741824, -30424), (8589934592, -47491), (68719476736, 31211), (549755813888, 19994), (4398046511104, -51205)])]
def certS_sq_10 : List (ℤ × SPoly) := [
  (1748, [(0, -200000), (1, -20402), (8, 39018), (64, 38814), (512, 38814), (4096, 38814), (32768, -142977), (262144, -21842), (2097152, -21842), (16777216, -21842), (134217728, -57816), (1073741824, -57816), (8589934592, -57816), (68719476736, -522), (549755813888, -522), (4398046511104, -522)]),
  (35, [(0, -19263), (1, 200000), (8, -82188), (64, 95312), (512, 95312), (4096, 95312), (32768, 8705), (262144, -36568), (2097152, -36568), (16777216, -36568), (134217728, 51910), (1073741824, 51910), (8589934592, 51910), (68719476736, -120274), (549755813888, -120274), (4398046511104, -120274)])]
def certS_sq_11 : List (ℤ × SPoly) := [
  (954, [(0, 22787), (1, -132141), (8, -192703), (64, 91003), (512, -56260), (4096, -56260), (32768, -200000), (262144, 48645), (2097152, 47757), (16777216, 47757), (134217728, 44069), (1073741824, -81580), (8589934592, -81580), (68719476736, 11893), (549755813888, 11893), (4398046511104, -176503)]),
  (296, [(512, -50117), (4096, 50117), (2097152, 182324), (16777216, -182324), (1073741824, -200000), (8589934592, 200000), (68719476736, -21301), (549755813888, 21301)])]
def certS_sq_12 : List (ℤ × SPoly) := [
  (1459112, [(0, -64778), (1, 7319), (8, -663), (64, -663), (512, 67859), (4096, 67859), (32768, -16889), (262144, -16889), (2097152, 88019), (16777216, 88019), (134217728, -4694), (1073741824, -27409), (8589934592, -27409), (68719476736, -27409), (549755813888, -27409), (4398046511104, 200000)]),
  (62887, [(0, 59000), (1, 2458), (8, -69680), (64, -69680), (512, 119116), (4096, 119116), (32768, -200000), (262144, -200000), (2097152, 23216), (16777216, 23216), (134217728, -197363), (1073741824, 61605), (8589934592, 61605), (68719476736, 61605), (549755813888, 61605), (4398046511104, -87346)]),
  (35630, [(8, -54121), (64, 54121), (32768, 105651), (262144, -105651), (1073741824, -200000), (8589934592, -200000), (68719476736, 200000), (549755813888, 200000)])]
def certS_sq_13 : List (ℤ × SPoly) := [
  (25691, [(0, 200000), (1, 6942), (8, 34280), (64, 34280), (512, 17600), (4096, 17600), (32768, -123), (262144, -123), (2097152, 44205), (16777216, 44205), (134217728, -23854), (1073741824, 40495), (8589934592, 40495), (68719476736, 40495), (549755813888, 40495), (4398046511104, 144844)]),
  (145, [(1073741824, -200000), (8589934592, 200000), (68719476736, 200000), (549755813888, -200000)]),
  (92, [(0, -674), (1, -42781), (8, -101371), (64, -101371), (512, -200000), (4096, -200000), (32768, 112929), (262144, 112929), (2097152, 57263), (16777216, 57263), (134217728, 9783), (1073741824, -52001), (8589934592, -52001), (68719476736, -52001), (549755813888, -52001), (4398046511104, 124572)])]
def certS_sq_14 : List (ℤ × SPoly) := [
  (2268, [(0, -19691), (1, -54988), (8, -200000), (64, -41846), (512, -63441), (4096, -63441), (32768, 22746), (262144, 61427), (2097152, 22721), (16777216, 22721), (134217728, 92324), (1073741824, -68138), (8589934592, -68138), (68719476736, -25182), (549755813888, -25182), (4398046511104, -192812)]),
  (220, [(0, -14666), (1, 122513), (8, 33147), (64, 83172), (512, 164599), (4096, 164599), (32768, 187811), (262144, 183808), (2097152, 73489), (16777216, 73489), (134217728, -200000), (1073741824, 2367), (8589934592, 2367), (68719476736, -78959), (549755813888, -78959), (4398046511104, -172971)]),
  (468, [(0, -14339), (1, -22108), (8, -18932), (64, -6984), (512, 20436), (4096, 20436), (32768, -200000), (262144, 31198), (2097152, 83071), (16777216, 83071), (134217728, -14734), (1073741824, 93078), (8589934592, 93078), (68719476736, -38247), (549755813888, -38247), (4398046511104, -41452)]),
  (93, [(512, -82273), (4096, 82273), (2097152, -179969), (16777216, 179969), (1073741824, 151360), (8589934592, -151360), (68719476736, -200000), (549755813888, 200000)])]
def certS_sq_15 : List (ℤ × SPoly) := [
  (13377, [(0, -200000), (1, 62080), (8, -89068), (64, -89068), (512, -71901), (4096, 137785), (32768, -79276), (262144, -79276), (2097152, -14808), (16777216, 124492), (134217728, -63801), (1073741824, -68483), (8589934592, 13210), (68719476736, -68483), (549755813888, 13210), (4398046511104, -5671)]),
  (2742, [(0, 19176), (1, -16539), (8, -104922), (64, -104922), (512, 143629), (4096, -19254), (32768, -93294), (262144, -93294), (2097152, 6056), (16777216, -200000), (134217728, -131866), (1073741824, 2716), (8589934592, 64596), (68719476736, 2716), (549755813888, 64596), (4398046511104, 70588)]),
  (317, [(8, -28227), (64, 28227), (32768, -167223), (262144, 167223), (1073741824, 200000), (8589934592, 35907), (68719476736, -200000), (549755813888, -35907)])]
def certS_sq_16 : List (ℤ × SPoly) := [
  (1293, [(0, 200000), (1, -83040), (8, -32783), (64, -32783), (512, -32783), (4096, -32783), (32768, -35068), (262144, -35068), (2097152, -35068), (16777216, -35068), (134217728, 4289), (1073741824, 4289), (8589934592, 4289), (68719476736, 4289), (549755813888, 4289), (4398046511104, 4289)])]
def certS_sq_17 : List (ℤ × SPoly) := [
  (62, [(0, 71961), (1, -34418), (8, 200000), (64, -100129), (512, -100129), (4096, -100129), (32768, -135820), (262144, 49761), (2097152, 49761), (16777216, 49761), (134217728, -11766), (1073741824, -11766), (8589934592, -11766), (68719476736, 21926), (549755813888, 21926), (4398046511104, 21926)])]
def certS_sq_18 : List (ℤ × SPoly) := [
  (106, [(0, 16962), (1, 175156), (8, -31255), (64, -79777), (512, -79777), (4096, -79777), (32768, -200000), (262144, 45300), (2097152, 45300), (16777216, 45300), (134217728, 43752), (1073741824, 43752), (8589934592, 43752), (68719476736, -87349), (549755813888, -87349), (4398046511104, -87349)])]
def certS_sq_19 : List (ℤ × SPoly) := [
  (36119, [(0, 200000), (1, 19531), (8, 1053), (64, 7752), (512, 7752), (4096, 7752), (32768, 1595), (262144, -2261), (2097152, -2261), (16777216, -2261), (134217728, -3534), (1073741824, -3534), (8589934592, -3534), (68719476736, 35779), (549755813888, 35779), (4398046511104, 35779)])]
def certS_sq_20 : List (ℤ × SPoly) := [
  (493, [(0, 139059), (1, -136763), (8, -200000), (64, 94931), (512, -22430), (4096, -22430), (32768, -167680), (262144, -33484), (2097152, 118439), (16777216, 118439), (134217728, -12358), (1073741824, 75023), (8589934592, 75023), (68719476736, -39784), (549755813888, -39784), (4398046511104, -99731)])]
def certS_sq_21 : List (ℤ × SPoly) := [
  (1223, [(0, -9423), (1, -93949), (8, 94871), (64, 94871), (512, 94871), (4096, 94871), (32768, -73660), (262144, -73660), (2097152, -73660), (16777216, -73660), (134217728, 200000), (1073741824, 200000), (8589934592, 200000), (68719476736, 200000), (549755813888, 200000), (4398046511104, 200000)]),
  (805, [(0, -200000), (1, -197798), (8, 123778), (64, 123778), (512, 123778), (4096, 123778), (32768, 141952), (262144, 141952), (2097152, 141952), (16777216, 141952), (134217728, -21346), (1073741824, -21346), (8589934592, -21346), (68719476736, -21346), (549755813888, -21346), (4398046511104, -21346)])]
def certS_sq_22 : List (ℤ × SPoly) := [
  (151, [(0, -70667), (1, 124773), (8, -50899), (64, -82597), (512, -82597), (4096, -82597), (32768, 200000), (262144, 72380), (2097152, 72380), (16777216, 72380), (134217728, -107826), (1073741824, -107826), (8589934592, -107826), (68719476736, -112484), (549755813888, -112484), (4398046511104, -112484)]),
  (80, [(64, -130157), (512, 164267), (4096, -34110), (262144, 158470), (2097152, -200000), (16777216, 41530), (134217728, -16608), (1073741824, 20960), (8589934592, -4352), (68719476736, -41200), (549755813888, 198413), (4398046511104, -157213)]),
  (86, [(64, 110680), (512, 53587), (4096, -164267), (262144, -134756), (2097152, -65244), (16777216, 200000), (134217728, 14122), (1073741824, 6838), (8589934592, -20960), (68719476736, -198413), (549755813888, 64727), (4398046511104, 133687)]),
  (42, [(0, 200000), (1, -118622), (8, -136210), (64, -63454), (512, -63454), (4096, -63454), (32768, -47428), (262144, 12990), (2097152, 12990), (16777216, 12990), (134217728, -78431), (1073741824, -78431), (8589934592, -78431), (68719476736, 36829), (549755813888, 36829), (4398046511104, 36829)])]
def certS_sq_23 : List (ℤ × SPoly) := [
  (50241, [(0, -113046), (1, 43654), (8, -118948), (64, 78787), (512, 78787), (4096, 78787), (32768, -200000), (262144, 108141), (2097152, 108141), (16777216, 108141), (134217728, 26895), (1073741824, 26895), (8589934592, 26895), (68719476736, 1267), (549755813888, 1267), (4398046511104, 1267)]),
  (26171, [(64, -103822), (512, 95887), (4096, 7935), (262144, -125782), (2097152, 116169), (16777216, 9613), (134217728, 41763), (1073741824, -38571), (8589934592, -3192), (68719476736, -15286), (549755813888, -184714), (4398046511104, 200000)]),
  (32278, [(64, 45723), (512, 58099), (4096, -103822), (262144, 55395), (2097152, 70388), (16777216, -125782), (134217728, -18392), (1073741824, -23370), (8589934592, 41763), (68719476736, 200000), (549755813888, -111920), (4398046511104, -88080)]),
  (3140, [(0, 36848), (1, 123372), (8, 104231), (64, -21809), (512, -21809), (4096, -21809), (32768, 196422), (262144, 200000), (2097152, 200000), (16777216, 200000), (134217728, -116145), (1073741824, -116145), (8589934592, -116145), (68719476736, 27313), (549755813888, 27313), (4398046511104, 27313)])]
def certS_sq_24 : List (ℤ × SPoly) := [
  (864, [(0, -125577), (1, -176749), (8, 87235), (64, 87235), (512, 19410), (4096, 19410), (32768, 6079), (262144, 6079), (2097152, -116281), (16777216, -116281), (134217728, 79031), (1073741824, 53553), (8589934592, 53553), (68719476736, 53553), (549755813888, 53553), (4398046511104, -200000)]),
  (499, [(0, -200000), (1, 164844), (8, 6568), (64, 6568), (512, 68774), (4096, 68774), (32768, -78936), (262144, -78936), (2097152, 91841), (16777216, 91841), (134217728, 60988), (1073741824, 93528), (8589934592, 93528), (68719476736, 93528), (549755813888, 93528), (4398046511104, 11656)]),
  (219, [(0, 87799), (1, 87593), (8, 86928), (64, 86928), (512, -200000), (4096, -200000), (32768, -72515), (262144, -72515), (2097152, -22260), (16777216, -22260), (134217728, 87105), (1073741824, 44694), (8589934592, 44694), (68719476736, 44694), (549755813888, 44694), (4398046511104, 8241)])]
def certS_sq_25 : List (ℤ × SPoly) := [
  (252896, [(0, 110140), (1, -72045), (8, -72045), (64, 45197), (512, 45197), (4096, 45197), (32768, -200000), (262144, -27031), (2097152, -27031), (16777216, -27031), (134217728, -27031), (1073741824, -27031), (8589934592, -27031), (68719476736, -88736), (549755813888, -88736), (4398046511104, -88736)]),
  (8802, [(262144, -153319), (2097152, 200000), (16777216, -46681), (134217728, 153319), (1073741824, -200000), (8589934592, 46681)]),
  (9157, [(262144, -139636), (2097152, -60364), (16777216, 200000), (134217728, 139636), (1073741824, 60364), (8589934592, -200000)])]
def certS_sq_26 : List (ℤ × SPoly) := [
  (105906, [(1073741824, -200000), (8589934592, 200000), (68719476736, 200000), (549755813888, -200000)]),
  (54553, [(0, -22906), (1, -6564), (8, -25877), (64, -25877), (512, -44830), (4096, -44830), (32768, 87586), (262144, 87586), (2097152, 171387), (16777216, 171387), (134217728, 3824), (1073741824, -81863), (8589934592, -81863), (68719476736, -81863), (549755813888, -81863), (4398046511104, -200000)])]
def certS_sq_27 : List (ℤ × SPoly) := [
  (233, [(0, 152037), (1, -8427), (8, 109352), (64, -17359), (512, 6861), (4096, 6861), (32768, 111789), (262144, 200000), (2097152, -72567), (16777216, -72567), (134217728, -38476), (1073741824, -4464), (8589934592, -4464), (68719476736, 76450), (549755813888, 76450), (4398046511104, -13186)])]
def certS_sq_28 : List (ℤ × SPoly) := [
  (445, [(0, -5981), (1, 94762), (8, 62820), (64, 62820), (512, -71681), (4096, 52633), (32768, -54036), (262144, -54036), (2097152, 26316), (16777216, -200000), (134217728, -150467), (1073741824, -24814), (8589934592, 32718), (68719476736, -24814), (549755813888, 32718), (4398046511104, -19938)]),
  (164, [(8, 11800), (64, -11800), (32768, -184988), (262144, 184988), (1073741824, -66291), (8589934592, 200000), (68719476736, 66291), (549755813888, -200000)])]
def certS_sq_29 : List (ℤ × SPoly) := [
  (113127, [(0, 65507), (1, 818), (8, 818), (64, 818), (512, 818), (4096, 70669), (32768, -200000), (262144, -6489), (2097152, -6489), (16777216, 17133), (134217728, -6489), (1073741824, -6489), (8589934592, 17133), (68719476736, -200000), (549755813888, 17133), (4398046511104, 17133)]),
  (29991, [(1, -23539), (8, 23539), (64, 36936), (512, -36936), (262144, 44306), (2097152, -200000), (16777216, 86383), (134217728, 200000), (1073741824, -44306), (8589934592, -86383), (549755813888, -135547), (4398046511104, 135547)]),
  (29991, [(1, -36936), (8, 36936), (64, -23539), (512, 23539), (262144, -200000), (2097152, -44306), (16777216, 135547), (134217728, 44306), (1073741824, 200000), (8589934592, -135547), (549755813888, 86383), (4398046511104, -86383)])]
def certS_sq_30 : List (ℤ × SPoly) := [
  (29, [(0, 32123), (1, -101159), (8, 100783), (64, 101669), (512, 101669), (4096, 83887), (32768, 32941), (262144, -95412), (2097152, -95412), (16777216, 59551), (134217728, -70196), (1073741824, -70196), (8589934592, 112711), (68719476736, 200000), (549755813888, -131661), (4398046511104, -131661)])]
def certS_sq_31 : List (ℤ × SPoly) := [
  (49327, [(0, 200000), (1, 35207), (8, 35207), (64, 35207), (512, 35207), (4096, -38684), (32768, 63851), (262144, 48152), (2097152, 48152), (16777216, 23295), (134217728, 48152), (1073741824, 48152), (8589934592, 23295), (68719476736, 63851), (549755813888, 23295), (4398046511104, 23295)])]
def certS_sq_32 : List (ℤ × SPoly) := [
  (568, [(0, 200000), (1, 60924), (8, 80753), (64, 45089), (512, 45089), (4096, 45089), (32768, -45927), (262144, 67000), (2097152, 67000), (16777216, 67000), (134217728, 52039), (1073741824, 52039), (8589934592, 52039), (68719476736, -425), (549755813888, -425), (4398046511104, -425)])]
def certS_sq_33 : List (ℤ × SPoly) := [
  (117, [(0, 200000), (1, 38691), (8, 38691), (64, 8513), (512, -21083), (4096, -21083), (32768, -167614), (262144, 45248), (2097152, 61542), (16777216, 61542), (134217728, 45248), (1073741824, 61542), (8589934592, 61542), (68719476736, 19852), (549755813888, 19852), (4398046511104, -144651)])]
def certS_sq_34 : List (ℤ × SPoly) := [
  (173, [(0, 19614), (1, 172840), (8, 172840), (64, 200000), (512, -112939), (4096, 158212), (32768, 45172), (262144, -51479), (2097152, -75638), (16777216, -23822), (134217728, -51479), (1073741824, -75638), (8589934592, -23822), (68719476736, 61036), (549755813888, -81108), (4398046511104, 64490)])]
def certS_sq_35 : List (ℤ × SPoly) := [
  (2525, [(64, -57088), (512, -17735), (4096, 74822), (262144, 152595), (2097152, 47405), (16777216, -200000), (134217728, -111460), (1073741824, -34626), (8589934592, 146087), (68719476736, -189514), (549755813888, 44920), (4398046511104, 144594)]),
  (2616, [(64, 52501), (512, -74822), (4096, 22322), (262144, -140334), (2097152, 200000), (16777216, -59666), (134217728, 102505), (1073741824, -146087), (8589934592, 43582), (68719476736, -56538), (549755813888, 189514), (4398046511104, -132976)])]
def certS_sq_36 : List (ℤ × SPoly) := [
  (6078, [(0, 200000), (1, 91890), (8, 91890), (64, 1461), (512, 1461), (4096, 1461), (32768, 42523), (262144, 45413), (2097152, 45413), (16777216, 45413), (134217728, 45413), (1073741824, 45413), (8589934592, 45413), (68719476736, 21645), (549755813888, 21645), (4398046511104, 21645)]),
  (165, [(1, 200000), (8, -200000), (262144, -54360), (2097152, -54360), (16777216, -54360), (134217728, 54360), (1073741824, 54360), (8589934592, 54360)]),
  (7, [(0, -92427), (1, -5827), (8, -5827), (64, 134672), (512, 134672), (4096, 134672), (32768, 200000), (262144, 46807), (2097152, 46807), (16777216, 46807), (134217728, 46807), (1073741824, 46807), (8589934592, 46807), (68719476736, -35302), (549755813888, -35302), (4398046511104, -35302)])]
def certS_sq_37 : List (ℤ × SPoly) := [
  (1710, [(0, -19694), (1, -200000), (8, -148919), (64, 56418), (512, -31142), (4096, -31142), (32768, 1572), (262144, 77635), (2097152, 21087), (16777216, 21087), (134217728, 3085), (1073741824, -9055), (8589934592, -9055), (68719476736, -7867), (549755813888, -7867), (4398046511104, -72181)]),
  (161, [(0, -109836), (1, -28443), (8, 41205), (64, -9954), (512, -29494), (4096, -29494), (32768, 34698), (262144, -200000), (2097152, 157237), (16777216, 157237), (134217728, 94241), (1073741824, -91949), (8589934592, -91949), (68719476736, 38398), (549755813888, 38398), (4398046511104, -62318)]),
  (61, [(0, -119909), (1, 65803), (8, -26122), (64, 178146), (512, -200000), (4096, -200000), (32768, 116897), (262144, -170188), (2097152, -103586), (16777216, -103586), (134217728, -176012), (1073741824, 93719), (8589934592, 93719), (68719476736, 50558), (549755813888, 50558), (4398046511104, -66982)])]
def certS_sq_38 : List (ℤ × SPoly) := [
  (90932, [(0, -58324), (1, -100641), (8, -100641), (64, 92086), (512, 37658), (4096, 37658), (32768, -160526), (262144, -26661), (2097152, 12957), (16777216, 12957), (134217728, -26661), (1073741824, 12957), (8589934592, 12957), (68719476736, 14058), (549755813888, 14058), (4398046511104, -200000)]),
  (25828, [(1, 44883), (8, -44883), (262144, -200000), (2097152, 180161), (16777216, 180161), (134217728, 200000), (1073741824, -180161), (8589934592, -180161)]),
  (4181, [(0, -103243), (1, 68033), (8, 68033), (64, -37010), (512, 200000), (4096, 200000), (32768, -40574), (262144, -21914), (2097152, -66901), (16777216, -66901), (134217728, -21914), (1073741824, -66901), (8589934592, -66901), (68719476736, -12077), (549755813888, -12077), (4398046511104, 39289)])]
def certS_sq_39 : List (ℤ × SPoly) := [
  (40631, [(0, -200000), (1, -49019), (8, -49019), (64, -618), (512, -618), (4096, 54880), (32768, -39815), (262144, -29630), (2097152, -29630), (16777216, 20788), (134217728, -29630), (1073741824, -29630), (8589934592, 20788), (68719476736, -11078), (549755813888, 12287), (4398046511104, 12287)]),
  (679, [(0, -5823), (1, -71633), (8, -71633), (64, -55277), (512, -55277), (4096, -30393), (32768, 200000), (262144, 10260), (2097152, 10260), (16777216, 49709), (134217728, 10260), (1073741824, 10260), (8589934592, 49709), (68719476736, -20649), (549755813888, 12048), (4398046511104, 12048)]),
  (127, [(1, 24335), (8, -24335), (262144, -10503), (2097152, -10503), (16777216, 200000), (134217728, 10503), (1073741824, 10503), (8589934592, -200000)])]
def certS_sq_40 : List (ℤ × SPoly) := [
  (30160, [(0, 200000), (1, -38884), (8, -22817), (64, -22817), (512, -22817), (4096, -22817), (32768, 30795), (262144, 30795), (2097152, 30795), (16777216, 30795), (134217728, 11054), (1073741824, 11054), (8589934592, 11054), (68719476736, 11054), (549755813888, 11054), (4398046511104, 11054)])]
def certS_sq_41 : List (ℤ × SPoly) := [
  (2862, [(0, -200000), (1, 83270), (8, -22983), (64, 20703), (512, 20703), (4096, 20703), (32768, -74756), (262144, -65970), (2097152, -65970), (16777216, -65970), (134217728, 21488), (1073741824, 21488), (8589934592, 21488), (68719476736, -14182), (549755813888, -14182), (4398046511104, -14182)]),
  (247, [(0, 9547), (1, 99410), (8, -93671), (64, -50581), (512, -50581), (4096, -50581), (32768, 200000), (262144, -50400), (2097152, -50400), (16777216, -50400), (134217728, 3281), (1073741824, 3281), (8589934592, 3281), (68719476736, 14453), (549755813888, 14453), (4398046511104, 14453)])]
def certS_sq_42 : List (ℤ × SPoly) := [
  (4022, [(0, 50193), (1, -200000), (8, 119126), (64, 18597), (512, 18597), (4096, 18597), (32768, 33236), (262144, 45732), (2097152, 45732), (16777216, 45732), (134217728, -38126), (1073741824, -38126), (8589934592, -38126), (68719476736, -36314), (549755813888, -36314), (4398046511104, -36314)])]
def certS_sq_43 : List (ℤ × SPoly) := [
  (1580, [(0, -44501), (1, 200000), (8, -71443), (64, -71443), (512, -12760), (4096, -12760), (32768, 27234), (262144, 27234), (2097152, -76623), (16777216, -76623), (134217728, -23327), (1073741824, 26098), (8589934592, 26098), (68719476736, 26098), (549755813888, 26098), (4398046511104, 52584)]),
  (450, [(512, 200000), (4096, -200000), (2097152, -26951), (16777216, 26951), (1073741824, -45169), (8589934592, 45169), (68719476736, -45169), (549755813888, 45169)])]
def certS_sq_44 : List (ℤ × SPoly) := [
  (2492, [(0, 195859), (1, 126859), (8, -147448), (64, -147448), (512, -147448), (4096, -147448), (32768, -131526), (262144, -131526), (2097152, -131526), (16777216, -131526), (134217728, 200000), (1073741824, 200000), (8589934592, 200000), (68719476736, 200000), (549755813888, 200000), (4398046511104, 200000)])]
def certS_sq_45 : List (ℤ × SPoly) := [
  (1821, [(0, 180192), (1, 200000), (8, 200000), (64, -191272), (512, -191272), (4096, -191272), (32768, 181192), (262144, -45212), (2097152, -45212), (16777216, -45212), (134217728, -45212), (1073741824, -45212), (8589934592, -45212), (68719476736, 33621), (549755813888, 33621), (4398046511104, 33621)]),
  (47, [(64, 81722), (512, -169478), (4096, 87756), (262144, -18474), (2097152, 38311), (16777216, -19838), (134217728, -18474), (1073741824, 38311), (8589934592, -19838), (68719476736, -103560), (549755813888, 200000), (4398046511104, -96440)]),
  (36, [(64, 169478), (512, -3975), (4096, -165502), (262144, -38311), (2097152, 899), (16777216, 37413), (134217728, -38311), (1073741824, 899), (8589934592, 37413), (68719476736, 195309), (549755813888, 4691), (4398046511104, -200000)])]

/-- Convert a weighted-square list `(w, L)` into a 61-bucket `BPoly`. -/
def qB (sqs : List (ℤ × SPoly)) : BPoly := ofSPoly (sumWeightedSq sqs)

/-- Boolean checker for the exact canonical orbit L1-slack condition `c0_rem ≥ negL1Rest`. -/
def checkL1Slack (p : SPoly) : Bool :=
  decide (0 ≤ constCoeff p - negL1Rest p)

end TypeSCertData

end BipartiteChoice
