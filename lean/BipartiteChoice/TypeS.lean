import BipartiteChoice.TypeSCertMain

/-!
# BipartiteChoice — Module 4b: Type `S` `P_5` 6-Face Variational Lower Bound (`BipartiteChoice/TypeS.lean`)

Establishes the exact `P_5` Type `S` lower bound (`Psi_suppS5_ge_two_fifths`):
1. Support-restriction, `S_5`-permutation invariance, `coordVec5_TypeSValid`, and exact
   star-forest expansion `Psi_le2_eq_PsiEmptyReal` (`111` minimal covers → `PsiEmptyReal`).
2. Pairwise-intersecting complement-graph dichotomy (`Star` vs `K_3`) and exact triple-cover
   factorization Lemma S1 (`Psi ≥ FUnivReal ≥ 2/5` on all `InPr 5`).
Downstream `BipartiteChoice/TypeSBridge.lean` completes `1 ≤ r ≤ 5 → P_5` padding, rational
witness `witnessTypeS` (`290695477/626166288 < 1451/3125`), `mainTheoremCTypeS_proved`, and
combinatorial `typeS_weight_ge_p_sq`.
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Support Restriction, `S_5`-Symmetry, `coordVec5`, and Star-Forest Bijection -/

section TypeSBase

/-- Restricting the support family to supports where `x` is nonzero preserves `Psi`. -/
lemma Psi_eq_of_zero {r : ℕ} {S S' : Finset (Finset (Fin r))} {J : Finset (Fin r)}
    {x : Finset (Fin r) → ℝ} (hsub : S' ⊆ S) (hzero : ∀ A ∈ S, A ∉ S' → x A = 0) :
    Psi S J x = Psi S' J x := by
  unfold Psi
  have hmc_sub : minimalCovers S' J ⊆ minimalCovers S J := by
    intro P hP
    rw [minimalCovers, mem_filter, mem_powerset] at hP ⊢
    exact ⟨hP.1.trans hsub, hP.2⟩
  symm
  refine Finset.sum_subset hmc_sub fun P hP hPnot => ?_
  have hnot_sub : ¬ P ⊆ S' := fun hPS' => hPnot (by
    rw [minimalCovers, mem_filter, mem_powerset] at hP ⊢; exact ⟨hPS', hP.2⟩)
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨A, hAP, hAnot⟩ := hnot_sub
  have hAS : A ∈ S := (mem_powerset.mp (mem_filter.mp hP).1) hAP
  exact Finset.prod_eq_zero hAP (hzero A hAS hAnot)

/-- Action of `σ : Equiv.Perm (Fin 5)` on support weight functions `Finset (Fin 5) → ℝ`. -/
def permSupp5 (σ : Equiv.Perm (Fin 5)) (x : Finset (Fin 5) → ℝ) (S : Finset (Fin 5)) : ℝ :=
  x (S.image σ)

lemma image_mem_suppS5 (σ : Equiv.Perm (Fin 5)) {S : Finset (Fin 5)} :
    S.image σ ∈ suppS 5 ↔ S ∈ suppS 5 := by
  simp only [suppS, mem_filter, mem_powerset, subset_univ, true_and,
    Finset.card_image_of_injective _ σ.injective]

lemma InPr5_perm (σ : Equiv.Perm (Fin 5)) {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x) :
    InPr 5 (permSupp5 σ x) := by
  refine ⟨fun S hS => hx.1 _ ((image_mem_suppS5 σ).mpr hS), fun i => ?_, fun P hP hcov => ?_⟩
  · have hbij : ∑ S ∈ (suppS 5).filter (fun S => i ∈ S), x (S.image σ) =
        ∑ T ∈ (suppS 5).filter (fun T => σ i ∈ T), x T := by
      refine Finset.sum_bij (fun S _ => S.image σ) ?_ ?_ ?_ ?_
      · intro S hS; obtain ⟨hS5, hiS⟩ := mem_filter.mp hS
        exact mem_filter.mpr ⟨(image_mem_suppS5 σ).mpr hS5, mem_image.mpr ⟨i, hiS, rfl⟩⟩
      · intro S₁ _ S₂ _ h; ext a
        have := congrArg (fun T => σ a ∈ T) h
        simpa [mem_image, σ.injective.eq_iff] using this
      · intro T hT; obtain ⟨hT5, hσiT⟩ := mem_filter.mp hT
        refine ⟨T.image σ.symm, mem_filter.mpr ⟨(image_mem_suppS5 σ.symm).mpr hT5,
          mem_image.mpr ⟨σ i, hσiT, σ.symm_apply_apply i⟩⟩, ?_⟩
        ext b; simp [mem_image]
      · intro _ _; rfl
    exact hbij.trans (hx.2.1 (σ i))
  · let Q := P.image (fun S => S.image σ)
    have hQcard : Q.card = P.card := Finset.card_image_of_injective P (fun S₁ S₂ h => by
      ext a; have := congrArg (fun T => σ a ∈ T) h; simpa [mem_image, σ.injective.eq_iff] using this)
    rw [← hQcard]
    refine hx.2.2 Q (fun T hT => ?_) (fun j _ => ?_)
    · obtain ⟨S, hSP, rfl⟩ := mem_image.mp hT
      exact ⟨(image_mem_suppS5 σ).mpr (hP S hSP).1, (hP S hSP).2⟩
    · obtain ⟨S, hSP, hjS⟩ := mem_biUnion.mp (hcov (mem_univ (σ.symm j)))
      exact mem_biUnion.mpr ⟨S.image σ, mem_image.mpr ⟨S, hSP, rfl⟩,
        mem_image.mpr ⟨σ.symm j, hjS, σ.apply_symm_apply j⟩⟩

lemma Psi_suppS5_perm (σ : Equiv.Perm (Fin 5)) (x : Finset (Fin 5) → ℝ) :
    Psi (suppS 5) Finset.univ (permSupp5 σ x) = Psi (suppS 5) Finset.univ x := by
  unfold Psi
  have hinjS : Function.Injective (fun S : Finset (Fin 5) => S.image σ) := fun S₁ S₂ h => by
    ext a; have := congrArg (fun T => σ a ∈ T) h; simpa [mem_image, σ.injective.eq_iff] using this
  have hcov_iff : ∀ P : Finset (Finset (Fin 5)),
      Covers (P.image (fun S => S.image σ)) Finset.univ ↔ Covers P Finset.univ := fun P => by
    constructor
    · intro h i _; obtain ⟨T, hT, hσi⟩ := mem_biUnion.mp (h (mem_univ (σ i)))
      obtain ⟨S, hSP, rfl⟩ := mem_image.mp hT
      obtain ⟨a, haS, haeq⟩ := mem_image.mp hσi
      exact mem_biUnion.mpr ⟨S, hSP, (σ.injective haeq) ▸ haS⟩
    · intro h j _; obtain ⟨S, hSP, hjS⟩ := mem_biUnion.mp (h (mem_univ (σ.symm j)))
      exact mem_biUnion.mpr ⟨S.image σ, mem_image.mpr ⟨S, hSP, rfl⟩,
        mem_image.mpr ⟨σ.symm j, hjS, σ.apply_symm_apply j⟩⟩
  refine Finset.sum_bij (fun P _ => P.image (fun S => S.image σ)) ?_ ?_ ?_ ?_
  · intro P hP
    rw [minimalCovers, mem_filter, mem_powerset] at hP ⊢
    refine ⟨fun T hT => ?_, (hcov_iff P).mpr hP.2.1, fun Q' hQ' hcovQ' => ?_⟩
    · obtain ⟨S, hSP, rfl⟩ := mem_image.mp hT; exact (image_mem_suppS5 σ).mpr (hP.1 hSP)
    · have hss : Q' ⊂ P.image (fun S => S.image σ) := mem_ssubsets.mp hQ'
      let P' := Q'.image (fun T => T.image σ.symm)
      have hP'img : P'.image (fun S => S.image σ) = Q' := by
        ext T; simp only [P', mem_image]; constructor
        · rintro ⟨_, ⟨T', hT', rfl⟩, rfl⟩
          have : (T'.image σ.symm).image σ = T' := by ext a; simp [mem_image]
          rwa [this]
        · intro hT; exact ⟨T.image σ.symm, ⟨T, hT, rfl⟩, by ext a; simp [mem_image]⟩
      have hP'ss : P' ⊂ P := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun S hS => ?_, fun heq => hss.ne (by rw [← hP'img, heq])⟩
        obtain ⟨T, hTQ', rfl⟩ := mem_image.mp hS
        obtain ⟨S', hS'P, rfl⟩ := mem_image.mp (hss.subset hTQ')
        have : (S'.image σ).image σ.symm = S' := by ext a; simp [mem_image]
        rwa [this]
      exact hP.2.2 P' (mem_ssubsets.mpr hP'ss) ((hcov_iff P').mp (hP'img.symm ▸ hcovQ'))
  · intro P₁ _ P₂ _ h; ext S
    have := congrArg (fun Q => S.image σ ∈ Q) h
    simpa [mem_image, hinjS.eq_iff] using this
  · intro Q hQ
    rw [minimalCovers, mem_filter, mem_powerset] at hQ
    let P := Q.image (fun T => T.image σ.symm)
    have hPimg : P.image (fun S => S.image σ) = Q := by
      ext T; simp only [P, mem_image]; constructor
      · rintro ⟨_, ⟨T', hT', rfl⟩, rfl⟩
        have : (T'.image σ.symm).image σ = T' := by ext a; simp [mem_image]
        rwa [this]
      · intro hT; exact ⟨T.image σ.symm, ⟨T, hT, rfl⟩, by ext a; simp [mem_image]⟩
    refine ⟨P, ?_, hPimg⟩
    rw [minimalCovers, mem_filter, mem_powerset]
    refine ⟨fun S hS => ?_, (hcov_iff P).mp (hPimg.symm ▸ hQ.2.1), fun P' hP' hcovP' => ?_⟩
    · obtain ⟨T, hTQ, rfl⟩ := mem_image.mp hS; exact (image_mem_suppS5 σ.symm).mpr (hQ.1 hTQ)
    · have hss : P' ⊂ P := mem_ssubsets.mp hP'
      have hQ'ss : P'.image (fun S => S.image σ) ⊂ Q := by
        rw [← hPimg]
        refine Finset.ssubset_iff_subset_ne.mpr ⟨image_subset_image hss.subset, fun heq => hss.ne ?_⟩
        ext S; have := congrArg (fun R => S.image σ ∈ R) heq; simpa [mem_image, hinjS.eq_iff] using this
      exact hQ.2.2 _ (mem_ssubsets.mpr hQ'ss) ((hcov_iff P').mpr hcovP')
  · intro P _; rw [Finset.prod_image (fun a _ b _ h => hinjS h)]; rfl

/-- Supports of size `1` or `2` on `Fin 5` (`5` singletons + `10` pairs). -/
def suppS5_le2 : Finset (Finset (Fin 5)) :=
  (suppS 5).filter (fun S => S.card ≤ 2)

/-- Pairs (size-`2` supports) on `Fin 5` (`10` pairs). -/
def pairs5S : Finset (Finset (Fin 5)) :=
  (suppS 5).filter (fun S => S.card = 2)

/-- Triples (size-`3` supports) on `Fin 5` (`10` triples). -/
def triples5S : Finset (Finset (Fin 5)) :=
  (suppS 5).filter (fun S => S.card = 3)

/-- 15-coordinate real vector `(m_0..m_4, x_{01}..x_{34})` extracted from `x : Finset (Fin 5) → ℝ`. -/
def coordVec5 (x : Finset (Fin 5) → ℝ) : ℕ → ℝ
  | 0 => ∑ T ∈ triples5S.filter (fun T => (0 : Fin 5) ∈ T), x T
  | 1 => ∑ T ∈ triples5S.filter (fun T => (1 : Fin 5) ∈ T), x T
  | 2 => ∑ T ∈ triples5S.filter (fun T => (2 : Fin 5) ∈ T), x T
  | 3 => ∑ T ∈ triples5S.filter (fun T => (3 : Fin 5) ∈ T), x T
  | 4 => ∑ T ∈ triples5S.filter (fun T => (4 : Fin 5) ∈ T), x T
  | 5 => x {0, 1} | 6 => x {0, 2} | 7 => x {0, 3} | 8 => x {0, 4}
  | 9 => x {1, 2} | 10 => x {1, 3} | 11 => x {1, 4}
  | 12 => x {2, 3} | 13 => x {2, 4} | 14 => x {3, 4}
  | _ => 0

lemma coordVec5_vert (x : Finset (Fin 5) → ℝ) (i : Fin 5) :
    coordVec5 x i.val = ∑ T ∈ triples5S.filter (fun T => i ∈ T), x T := by
  fin_cases i <;> rfl

lemma coordVec5_edge (x : Finset (Fin 5) → ℝ) {i j : Fin 5} (hij : i ≠ j) :
    coordVec5 x (edgeVar i.val j.val) = x {i, j} := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | rfl | (change x _ = x _; congr 1; decide)

lemma sum_suppS5_split (x : Finset (Fin 5) → ℝ) (i : Fin 5) :
    ∑ S ∈ (suppS 5).filter (fun S => i ∈ S), x S =
      x {i} + (∑ j ∈ Finset.univ.erase i, x {i, j}) +
      ∑ T ∈ triples5S.filter (fun T => i ∈ T), x T := by
  let F1 := (suppS 5).filter (fun S => i ∈ S ∧ S.card = 1)
  let F2 := (suppS 5).filter (fun S => i ∈ S ∧ S.card = 2)
  let F3 := (suppS 5).filter (fun S => i ∈ S ∧ S.card = 3)
  have hpart : (suppS 5).filter (fun S => i ∈ S) = (F1 ∪ F2) ∪ F3 := by
    ext S; simp only [F1, F2, F3, suppS, mem_union, mem_filter, mem_powerset, subset_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h3⟩, hi⟩; have : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨⟨h1, h3⟩, hi, h⟩)
      · exact Or.inl (Or.inr ⟨⟨h1, h3⟩, hi, h⟩)
      · exact Or.inr ⟨⟨h1, h3⟩, hi, h⟩
    · rintro ((⟨h, hi, _⟩ | ⟨h, hi, _⟩) | ⟨h, hi, _⟩) <;> exact ⟨h, hi⟩
  have hd12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun S h1 h2 => by
    have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  have hd123 : Disjoint (F1 ∪ F2) F3 := Finset.disjoint_left.mpr fun S h12 h3 => by
    have c3 := (mem_filter.mp h3).2.2
    rcases mem_union.mp h12 with h1 | h2
    · have := (mem_filter.mp h1).2.2; omega
    · have := (mem_filter.mp h2).2.2; omega
  rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
  have hF1 : F1 = {{i}} := by
    ext S; simp only [F1, suppS, mem_filter, mem_powerset, subset_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨_, hi, hcard⟩; exact Finset.card_eq_one.mp hcard |>.elim fun a ha => by
        subst ha; simp only [mem_singleton] at hi; rw [hi]
    · rintro rfl; simp
  have hF2 : ∑ S ∈ F2, x S = ∑ j ∈ Finset.univ.erase i, x {i, j} := by
    symm
    refine Finset.sum_bij (fun j _ => ({i, j} : Finset (Fin 5))) ?_ ?_ ?_ ?_
    · intro j hj; have hji : j ≠ i := (mem_erase.mp hj).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by rw [Finset.card_pair hji.symm]; omega⟩,
        by simp, Finset.card_pair hji.symm⟩
    · intro j₁ hj₁ j₂ hj₂ h
      have hne1 : j₁ ≠ i := (mem_erase.mp hj₁).1
      have hmem : j₁ ∈ ({i, j₂} : Finset (Fin 5)) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.resolve_left hne1
    · intro S hS; obtain ⟨_, hiS, hcard⟩ := mem_filter.mp hS
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by rw [card_erase_of_mem hiS]; omega)
      have hji : j ≠ i := (mem_erase.mp hj).1
      have hjS : j ∈ S := (mem_erase.mp hj).2
      refine ⟨j, mem_erase.mpr ⟨hji, mem_univ j⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro a ha; simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption
      · rw [Finset.card_pair hji.symm, hcard]
    · intro _ _; rfl
  have hF3 : ∑ S ∈ F3, x S = ∑ T ∈ triples5S.filter (fun T => i ∈ T), x T :=
    Finset.sum_congr (by ext S; simp only [F3, triples5S, mem_filter]; tauto) (fun _ _ => rfl)
  rw [hF1, Finset.sum_singleton, hF2, hF3]

lemma sVal_coordVec5 {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x) (i : Fin 5) :
    sVal (coordVec5 x) i = x {i} := by
  unfold sVal
  rw [coordVec5_vert]
  have hpair : ∑ j ∈ Finset.univ.erase i, coordVec5 x (edgeVar i.val j.val) =
      ∑ j ∈ Finset.univ.erase i, x {i, j} :=
    Finset.sum_congr rfl fun j hj => coordVec5_edge x (mem_erase.mp hj).1.symm
  rw [hpair]
  have hrow := hx.2.1 i
  rw [sum_suppS5_split] at hrow
  linarith

lemma sum_coordVec5_triples (x : Finset (Fin 5) → ℝ) :
    ∑ i : Fin 5, coordVec5 x i.val = 3 * ∑ T ∈ triples5S, x T := by
  simp_rw [coordVec5_vert]
  have hswap : ∑ i : Fin 5, ∑ T ∈ triples5S.filter (fun T => i ∈ T), x T =
      ∑ T ∈ triples5S, ∑ i ∈ T, x T := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hswap]
  have hterm : ∀ T ∈ triples5S, ∑ _i ∈ T, x T = 3 * x T := fun T hT => by
    rw [Finset.sum_const, (mem_filter.mp hT).2, nsmul_eq_mul]; norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

lemma coordVec5_TypeSValid {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x) :
    TypeSValid (coordVec5 x) where
  hv0 k := by
    match k with
    | 0 | 1 | 2 | 3 | 4 =>
      change 0 ≤ ∑ T ∈ triples5S.filter _, x T
      exact Finset.sum_nonneg fun T hT => hx.1 T (mem_filter.mp (mem_filter.mp hT).1).1
    | 5 => exact hx.1 {0, 1} (by decide) | 6 => exact hx.1 {0, 2} (by decide)
    | 7 => exact hx.1 {0, 3} (by decide) | 8 => exact hx.1 {0, 4} (by decide)
    | 9 => exact hx.1 {1, 2} (by decide) | 10 => exact hx.1 {1, 3} (by decide)
    | 11 => exact hx.1 {1, 4} (by decide) | 12 => exact hx.1 {2, 3} (by decide)
    | 13 => exact hx.1 {2, 4} (by decide) | 14 => exact hx.1 {3, 4} (by decide)
    | k + 15 => exact le_refl 0
  hv1 k := by
    have hle : ∀ (i : Fin 5) (F : Finset (Finset (Fin 5))), F ⊆ (suppS 5).filter (fun S => i ∈ S) →
        ∑ S ∈ F, x S ≤ 1 := fun i F hF => by
      calc ∑ S ∈ F, x S ≤ ∑ S ∈ (suppS 5).filter (fun S => i ∈ S), x S :=
            Finset.sum_le_sum_of_subset_of_nonneg hF fun S hS _ => hx.1 S (mem_filter.mp hS).1
        _ = 1 := hx.2.1 i
    have hpair_le : ∀ (i j : Fin 5), i ≠ j → x {i, j} ≤ 1 := fun i j hij => by
      have h1 := hle i {{i, j}} (fun S hS => by
        rw [mem_singleton.mp hS]; exact mem_filter.mpr ⟨by simp [suppS, Finset.card_pair hij], by simp⟩)
      simpa using h1
    match k with
    | 0 => exact hle 0 _ (fun T hT => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hT).1).1, (mem_filter.mp hT).2⟩)
    | 1 => exact hle 1 _ (fun T hT => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hT).1).1, (mem_filter.mp hT).2⟩)
    | 2 => exact hle 2 _ (fun T hT => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hT).1).1, (mem_filter.mp hT).2⟩)
    | 3 => exact hle 3 _ (fun T hT => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hT).1).1, (mem_filter.mp hT).2⟩)
    | 4 => exact hle 4 _ (fun T hT => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hT).1).1, (mem_filter.mp hT).2⟩)
    | 5 => exact hpair_le 0 1 (by decide) | 6 => exact hpair_le 0 2 (by decide)
    | 7 => exact hpair_le 0 3 (by decide) | 8 => exact hpair_le 0 4 (by decide)
    | 9 => exact hpair_le 1 2 (by decide) | 10 => exact hpair_le 1 3 (by decide)
    | 11 => exact hpair_le 1 4 (by decide) | 12 => exact hpair_le 2 3 (by decide)
    | 13 => exact hpair_le 2 4 (by decide) | 14 => exact hpair_le 3 4 (by decide)
    | k + 15 => exact zero_le_one
  hS i := by
    rw [sVal_coordVec5 hx i]
    exact hx.1 {i} (by simp [suppS])
  hQ i := by
    unfold qVal
    rw [sum_coordVec5_triples, coordVec5_vert]
    have hle : ∑ T ∈ triples5S.filter (fun T => i ∈ T), x T ≤ ∑ T ∈ triples5S, x T :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun T hT _ => hx.1 T (mem_filter.mp hT).1
    linarith

/-- Valid pair-edge sets `E ⊆ pairs5S` where every pair has a private vertex (`star-forests`). -/
def validEdgeSets5 : Finset (Finset (Finset (Fin 5))) :=
  pairs5S.powerset.filter (fun E => ∀ e ∈ E, ∃ v ∈ e, ∀ e' ∈ E, e' ≠ e → v ∉ e')

/-- Complete a valid edge set `E` by adjoining singleton supports for all uncovered vertices. -/
def mkLe2Cover (E : Finset (Finset (Fin 5))) : Finset (Finset (Fin 5)) :=
  E ∪ (Finset.univ \ E.biUnion id).image (fun v => ({v} : Finset (Fin 5)))

/-- Exact star-forest bijection `minimalCovers suppS5_le2 univ ↔ validEdgeSets5`. -/
lemma Psi_le2_eq_sum_validEdgeSets (x : Finset (Fin 5) → ℝ) :
    Psi suppS5_le2 Finset.univ x =
      ∑ E ∈ validEdgeSets5, (∏ e ∈ E, x e) * ∏ v ∈ Finset.univ \ E.biUnion id, x {v} := by
  unfold Psi
  have hsing_inj : Function.Injective (fun v : Fin 5 => ({v} : Finset (Fin 5))) :=
    fun a b h => Finset.singleton_injective h
  have hdisj : ∀ E ∈ validEdgeSets5, Disjoint E ((Finset.univ \ E.biUnion id).image (fun v => ({v} : Finset (Fin 5)))) := by
    intro E hE; rw [Finset.disjoint_left]
    intro S hSE hSimg
    obtain ⟨v, _, rfl⟩ := mem_image.mp hSimg
    have hcard := (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hE).1) hSE)).2
    simp at hcard
  symm
  refine Finset.sum_bij (fun E _ => mkLe2Cover E) ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨hEsub, hEpriv⟩ := mem_filter.mp hE
    have hEp : E ⊆ pairs5S := mem_powerset.mp hEsub
    rw [isMinimalCover_iff_private]
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      rcases mem_union.mp hS with hSE | hSimg
      · have h := mem_filter.mp (hEp hSE); exact mem_filter.mpr ⟨h.1, by omega⟩
      · obtain ⟨v, _, rfl⟩ := mem_image.mp hSimg; simp [suppS5_le2, suppS]
    · intro v _
      by_cases hv : v ∈ E.biUnion id
      · obtain ⟨e, heE, hve⟩ := mem_biUnion.mp hv
        exact ⟨e, mem_union_left _ heE, hve⟩
      · exact ⟨{v}, mem_union_right _ (mem_image.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩, rfl⟩), mem_singleton_self v⟩
    · intro A hA
      rcases mem_union.mp hA with hAE | hAimg
      · obtain ⟨v, hvA, hvuniq⟩ := hEpriv A hAE
        refine ⟨v, mem_univ v, hvA, fun B hB hBA hvB => ?_⟩
        rcases mem_union.mp hB with hBE | hBimg
        · exact hvuniq B hBE hBA hvB
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp hBimg
          have hvw : v = w := mem_singleton.mp hvB
          subst hvw
          exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨A, hAE, hvA⟩)
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hAimg
        refine ⟨v, mem_univ v, mem_singleton_self v, fun B hB hBA hvB => ?_⟩
        rcases mem_union.mp hB with hBE | hBimg
        · exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨B, hBE, hvB⟩)
        · obtain ⟨w, _, rfl⟩ := mem_image.mp hBimg
          exact hBA (by rw [mem_singleton.mp hvB])
  · intro E₁ hE₁ E₂ hE₂ heq
    have hE1p : E₁ ⊆ pairs5S := mem_powerset.mp (mem_filter.mp hE₁).1
    have hE2p : E₂ ⊆ pairs5S := mem_powerset.mp (mem_filter.mp hE₂).1
    ext e
    constructor
    · intro he1
      have hcard := (mem_filter.mp (hE1p he1)).2
      have hmem : e ∈ mkLe2Cover E₂ := heq ▸ mem_union_left _ he1
      rcases mem_union.mp hmem with he2 | himg
      · exact he2
      · obtain ⟨v, _, rfl⟩ := mem_image.mp himg; simp at hcard
    · intro he2
      have hcard := (mem_filter.mp (hE2p he2)).2
      have hmem : e ∈ mkLe2Cover E₁ := heq.symm ▸ mem_union_left _ he2
      rcases mem_union.mp hmem with he1 | himg
      · exact he1
      · obtain ⟨v, _, rfl⟩ := mem_image.mp himg; simp at hcard
  · intro P hP
    rw [isMinimalCover_iff_private] at hP
    obtain ⟨hPsub, hPcov, hPpriv⟩ := hP
    let E := P.filter (fun S => S.card = 2)
    have hEval : E ∈ validEdgeSets5 := by
      refine mem_filter.mpr ⟨mem_powerset.mpr fun e he => ?_, fun e he => ?_⟩
      · obtain ⟨heP, hec⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(mem_filter.mp (hPsub heP)).1, hec⟩
      · obtain ⟨v, _, hve, hvuniq⟩ := hPpriv e (mem_filter.mp he).1
        exact ⟨v, hve, fun e' he' hne => hvuniq e' (mem_filter.mp he').1 hne⟩
    refine ⟨E, hEval, ?_⟩
    ext S; simp only [mkLe2Cover, mem_union, E, mem_filter, mem_image, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (⟨hSP, _⟩ | ⟨v, hvnot, rfl⟩)
      · exact hSP
      · obtain ⟨A, hAP, hvA⟩ := hPcov v (mem_univ v)
        have hAsub := mem_filter.mp (hPsub hAP)
        have hA1 : A.card = 1 := by
          have h13 := (mem_filter.mp hAsub.1).2
          have hle2 := hAsub.2
          by_contra hne1
          have hc2 : A.card = 2 := by omega
          exact hvnot (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hAP, hc2⟩, hvA⟩)
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hA1
        exact (mem_singleton.mp hvA) ▸ hAP
    · intro hSP
      have hSsub := mem_filter.mp (hPsub hSP)
      have h13 := (mem_filter.mp hSsub.1).2
      have hle2 := hSsub.2
      by_cases hc2 : S.card = 2
      · exact Or.inl ⟨hSP, hc2⟩
      · have hc1 : S.card = 1 := by omega
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        refine Or.inr ⟨v, ?_, rfl⟩
        intro hvin
        obtain ⟨e, heE, hve⟩ := mem_biUnion.mp hvin
        obtain ⟨heP, hec⟩ := mem_filter.mp heE
        obtain ⟨w, _, hwv, hwuniq⟩ := hPpriv {v} hSP
        have hweq : w = v := mem_singleton.mp hwv
        subst hweq
        exact hwuniq e heP (fun h => by subst h; simp at hec) hve
  · intro E hE
    unfold mkLe2Cover
    rw [Finset.prod_union (hdisj E hE), Finset.prod_image (fun a _ b _ h => hsing_inj h)]

/-- Equivariant `S_5` action on edge families `E ⊆ pairs5S`. -/
private def act5E (τ : Equiv.Perm (Fin 5)) (E : Finset (Finset (Fin 5))) : Finset (Finset (Fin 5)) :=
  E.image (fun S => S.image τ)

private lemma act5E_injective (τ : Equiv.Perm (Fin 5)) : Function.Injective (act5E τ) := by
  have hinjS : Function.Injective (fun S : Finset (Fin 5) => S.image τ) := fun S₁ S₂ h => by
    ext z; have := congrArg (fun T => τ z ∈ T) h; simpa [mem_image, τ.injective.eq_iff] using this
  intro E₁ E₂ h; ext S
  have := congrArg (fun R => S.image τ ∈ R) h
  simpa [act5E, mem_image, hinjS.eq_iff] using this

private lemma sum_perm_orbit_eq (g : Equiv.Perm (Fin 5) → Finset (Finset (Fin 5)))
    (C : Finset (Finset (Finset (Fin 5)))) (w : Finset (Finset (Fin 5)) → ℝ)
    (m k : ℕ) (hk : (k : ℝ) ≠ 0) (hm : C.card = m) (hmk : m * k = 120)
    (hmaps : ∀ σ, g σ ∈ C)
    (hequiv : ∀ τ ρ, g (τ * ρ) = act5E τ (g ρ))
    (hsurj : ∀ E ∈ C, ∃ τ : Equiv.Perm (Fin 5), g τ = E) :
    (1 / (k : ℝ)) * ∑ σ : Equiv.Perm (Fin 5), w (g σ) = ∑ E ∈ C, w E := by
  have hfib_eq : ∀ E ∈ C,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => g σ = E)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => g σ = g 1)).card := by
    intro E hE
    obtain ⟨τ, rfl⟩ := hsurj E hE
    refine Finset.card_bij (fun σ _ => τ.symm * σ) ?_ ?_ ?_
    · intro σ hσ; simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      have hmul : τ * (τ.symm * σ) = σ := by ext z; simp
      have h1 : act5E τ (g (τ.symm * σ)) = act5E τ (g 1) := by
        rw [← hequiv, ← hequiv, hmul, mul_one]; exact hσ
      exact act5E_injective τ h1
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ; refine ⟨τ * σ, ?_, by ext z; simp⟩
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      have h1 : g (τ * σ) = act5E τ (g 1) := by rw [hequiv, hσ]
      have h2 : g (τ * 1) = act5E τ (g 1) := hequiv τ 1
      simpa using h1.trans h2.symm
  have htot : ∑ E ∈ C, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => g σ = E)).card = 120 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := C) (fun σ _ => hmaps σ)
    have h120 : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, hm, smul_eq_mul] at htot
  have hfib : ∀ E ∈ C, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => g σ = E)).card = k := fun E hE => by
    have hmpos : 0 < m := by nlinarith
    rw [hfib_eq E hE]; nlinarith
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := C) (fun σ _ => hmaps σ)]
  have hsum : ∀ E ∈ C, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => g σ = E), w (g σ) = (k : ℝ) * w E :=
    fun E hE => by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], Finset.sum_const, hfib E hE, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum]; field_simp [hk]

/-- Helper constructing `τ : Equiv.Perm (Fin 5)` from 5 pairwise distinct vertices. -/
private lemma exists_perm5_of_distinct {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∃ τ : Equiv.Perm (Fin 5), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d ∧ τ 4 = e := by
  let f : Fin 5 → Fin 5 := ![a, b, c, d, e]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij
    all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2500000 in
/-- Exact closed 5-part formula `Psi suppS5_le2 univ x = PsiEmptyReal (coordVec5 x)` for `x ∈ InPr 5`. -/
lemma Psi_le2_eq_PsiEmptyReal {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x) :
    Psi suppS5_le2 Finset.univ x = PsiEmptyReal (coordVec5 x) := by
  let w : Finset (Finset (Fin 5)) → ℝ := fun E =>
    (∏ e ∈ E, x e) * ∏ v ∈ Finset.univ \ E.biUnion id, x {v}
  rw [Psi_le2_eq_sum_validEdgeSets]
  let C_emp : Finset (Finset (Finset (Fin 5))) := {∅}
  let C_star : Finset (Finset (Finset (Fin 5))) := validEdgeSets5.filter (fun E => E.Nonempty ∧ ∃ c : Fin 5, ∀ e ∈ E, c ∈ e)
  let C_e1 : Finset (Finset (Finset (Fin 5))) := validEdgeSets5.filter (fun E => E.card = 1)
  let C_m2 : Finset (Finset (Finset (Fin 5))) := validEdgeSets5.filter (fun E => E.card = 2 ∧ ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → Disjoint e₁ e₂)
  let C_k2p3 : Finset (Finset (Finset (Fin 5))) := validEdgeSets5.filter (fun E => E.card = 3 ∧ ¬ ∃ c : Fin 5, ∀ e ∈ E, c ∈ e)
  have hpart : validEdgeSets5 = C_emp ∪ C_star ∪ C_m2 ∪ C_k2p3 := by
    ext E; simp only [C_emp, C_star, C_m2, C_k2p3, mem_union, mem_singleton, mem_filter]
    constructor
    · intro hE
      by_cases h0 : E = ∅; · exact Or.inl (Or.inl (Or.inl h0))
      have hne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases hst : ∃ c : Fin 5, ∀ e ∈ E, c ∈ e; · exact Or.inl (Or.inl (Or.inr ⟨hE, hne, hst⟩))
      obtain ⟨hEsub, hEpriv⟩ := mem_filter.mp hE
      have hEp : E ⊆ pairs5S := mem_powerset.mp hEsub
      choose p hp_in hp_uniq using hEpriv
      let L := E.attach.image (fun e => p e.1 e.2)
      have hLcard : L.card = E.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
          by_contra hneab; exact hp_uniq a.1 a.2 b.1 b.2 (Ne.symm hneab) (h ▸ hp_in b.1 b.2))), Finset.card_attach]
      have hcard_le4 : E.card ≤ 4 := by
        by_contra hge5
        have hle5 : L.card ≤ 5 := le_trans (Finset.card_le_univ L) (by simp)
        have hLuniv : L = Finset.univ := Finset.eq_univ_of_card L (by simp; omega)
        obtain ⟨e₀, he₀⟩ := hne
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (e₀.erase (p e₀ he₀)).card by
          rw [card_erase_of_mem (hp_in e₀ he₀), (mem_filter.mp (hEp he₀)).2]; omega)
        obtain ⟨⟨e₁, he₁⟩, _, hpe1⟩ := mem_image.mp (hLuniv ▸ mem_univ u)
        exact hp_uniq e₁ he₁ e₀ he₀ (fun h => (mem_erase.mp hu).1 (by subst h; exact hpe1.symm)) (hpe1 ▸ (mem_erase.mp hu).2)
      have hcard_ne1 : E.card ≠ 1 := fun hc1 => by
        obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp (hEp (mem_singleton_self e))).2]; omega)
        exact hst ⟨c, fun e' he' => (mem_singleton.mp he') ▸ hc⟩
      have hcard_ne4 : E.card ≠ 4 := fun hc4 => by
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (show (Finset.univ \ L).card = 1 by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hLcard, hc4])
        apply hst; refine ⟨c, fun e he => ?_⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (e.erase (p e he)).card by
          rw [card_erase_of_mem (hp_in e he), (mem_filter.mp (hEp he)).2]; omega)
        have hunotL : u ∉ L := fun huL => by
          obtain ⟨⟨e₁, he₁⟩, _, hpe1⟩ := mem_image.mp huL
          exact hp_uniq e₁ he₁ e he (fun h => (mem_erase.mp hu).1 (by subst h; exact hpe1.symm)) (hpe1 ▸ (mem_erase.mp hu).2)
        exact (mem_singleton.mp (hc_eq ▸ mem_sdiff.mpr ⟨mem_univ u, hunotL⟩)) ▸ (mem_erase.mp hu).2
      have hpos : 0 < E.card := Finset.card_pos.mpr hne
      rcases (show E.card = 2 ∨ E.card = 3 by omega) with hc2 | hc3
      · refine Or.inl (Or.inr ⟨hE, hc2, fun e₁ he₁ e₂ he₂ hne12 => Finset.disjoint_left.mpr fun c hc1 hc2' => ?_⟩)
        apply hst; refine ⟨c, fun e he => ?_⟩
        have hpair : E = {e₁, e₂} := (Finset.eq_of_subset_of_card_le
          (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hne12, hc2])).symm
        rw [hpair] at he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption
      · exact Or.inr ⟨hE, hc3, hst⟩
    · rintro (((rfl | ⟨hE, _, _⟩) | ⟨hE, _, _⟩) | ⟨hE, _, _⟩)
      · exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ h => (notMem_empty _ h).elim⟩
      · exact hE
      · exact hE
      · exact hE
  have hd_es : Disjoint C_emp C_star := Finset.disjoint_left.mpr fun E h1 h2 => by
    rw [mem_singleton.mp h1] at h2; simp [C_star] at h2
  have hd_esm : Disjoint (C_emp ∪ C_star) C_m2 := Finset.disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨_, hc2, hdisj2⟩ := mem_filter.mp h2
    rcases mem_union.mp h1 with he | hs
    · rw [mem_singleton.mp he] at hc2; simp at hc2
    · obtain ⟨_, _, c, hc⟩ := mem_filter.mp hs
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
      exact Finset.disjoint_left.mp (hdisj2 e₁ he₁ e₂ he₂ hne) (hc e₁ he₁) (hc e₂ he₂)
  have hd_all : Disjoint (C_emp ∪ C_star ∪ C_m2) C_k2p3 := Finset.disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨_, hc3, hnst⟩ := mem_filter.mp h2
    rcases mem_union.mp h1 with h1' | hm
    · rcases mem_union.mp h1' with he | hs
      · rw [mem_singleton.mp he] at hc3; simp at hc3
      · exact hnst (mem_filter.mp hs).2.2
    · have := (mem_filter.mp hm).2.1; omega
  change ∑ E ∈ validEdgeSets5, w E = _
  rw [hpart, Finset.sum_union hd_all, Finset.sum_union hd_esm, Finset.sum_union hd_es]
  have hS1 : ∑ E ∈ C_emp, w E = ∏ i : Fin 5, sVal (coordVec5 x) i := by
    simp only [C_emp, Finset.sum_singleton, w, Finset.prod_empty, one_mul, Finset.biUnion_empty, Finset.sdiff_empty]
    exact Finset.prod_congr rfl fun i _ => (sVal_coordVec5 hx i).symm
  have hstar_sum : ∑ c : Fin 5, ((∏ j ∈ Finset.univ.erase c, (sVal (coordVec5 x) j + coordVec5 x (edgeVar c.val j.val))) -
      ∏ j ∈ Finset.univ.erase c, sVal (coordVec5 x) j) = (∑ E ∈ C_star, w E) + ∑ E ∈ C_e1, w E := by
    have hstar_c : ∀ c : Fin 5,
        (∏ j ∈ Finset.univ.erase c, (sVal (coordVec5 x) j + coordVec5 x (edgeVar c.val j.val))) -
        (∏ j ∈ Finset.univ.erase c, sVal (coordVec5 x) j) =
        ∑ E ∈ C_star.filter (fun E => ∀ e ∈ E, c ∈ e), w E := by
      intro c
      rw [Finset.prod_congr rfl (fun j hj => by rw [sVal_coordVec5 hx j, coordVec5_edge x (mem_erase.mp hj).1.symm, add_comm]),
          Finset.prod_congr rfl (fun j _ => sVal_coordVec5 hx j),
          Finset.prod_add (fun j => x {c, j}) (fun j => x {j}) (Finset.univ.erase c)]
      have hpow_split : (Finset.univ.erase c).powerset = insert ∅ ((Finset.univ.erase c).powerset.filter Finset.Nonempty) := by
        ext T; simp only [mem_insert, mem_filter, mem_powerset]
        by_cases hT : T = ∅; · subst hT; simp
        · simp [hT, Finset.nonempty_iff_ne_empty.mpr hT]
      rw [hpow_split, Finset.sum_insert (by simp)]
      simp only [Finset.sdiff_empty, Finset.prod_empty, one_mul, add_sub_cancel_left]
      refine Finset.sum_bij (fun T _ => T.image (fun j => ({c, j} : Finset (Fin 5)))) ?_ ?_ ?_ ?_
      · intro T hT; obtain ⟨hTsub, hTne⟩ := mem_filter.mp hT
        have hTsub' : T ⊆ Finset.univ.erase c := mem_powerset.mp hTsub
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun e he => ?_, fun e he => ?_⟩,
          hTne.image _, ⟨c, fun e he => by obtain ⟨j, _, rfl⟩ := mem_image.mp he; simp⟩⟩,
          fun e he => by obtain ⟨j, _, rfl⟩ := mem_image.mp he; simp⟩
        · obtain ⟨j, hjT, rfl⟩ := mem_image.mp he
          simp [pairs5S, suppS, Finset.card_pair (mem_erase.mp (hTsub' hjT)).1.symm]
        · obtain ⟨j, hjT, rfl⟩ := mem_image.mp he
          have hjc : j ≠ c := (mem_erase.mp (hTsub' hjT)).1
          refine ⟨j, by simp, fun e' he' hne hje' => ?_⟩
          obtain ⟨j', _, rfl⟩ := mem_image.mp he'
          simp only [mem_insert, mem_singleton] at hje'; exact hne (by rw [hje'.resolve_left hjc])
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : T₁ ⊆ Finset.univ.erase c := mem_powerset.mp (mem_filter.mp hT₁).1
        have h2 : T₂ ⊆ Finset.univ.erase c := mem_powerset.mp (mem_filter.mp hT₂).1
        ext j; constructor <;> intro hj
        · have hjc := (mem_erase.mp (h1 hj)).1
          obtain ⟨j', hj', hpair⟩ := mem_image.mp (heq ▸ mem_image.mpr ⟨j, hj, rfl⟩)
          have hm : j ∈ ({c, j'} : Finset (Fin 5)) := hpair ▸ by simp
          simp only [mem_insert, mem_singleton] at hm; exact (hm.resolve_left hjc) ▸ hj'
        · have hjc := (mem_erase.mp (h2 hj)).1
          obtain ⟨j', hj', hpair⟩ := mem_image.mp (heq.symm ▸ mem_image.mpr ⟨j, hj, rfl⟩)
          have hm : j ∈ ({c, j'} : Finset (Fin 5)) := hpair ▸ by simp
          simp only [mem_insert, mem_singleton] at hm; exact (hm.resolve_left hjc) ▸ hj'
      · intro E hE
        obtain ⟨hEst, hEc⟩ := mem_filter.mp hE
        obtain ⟨hEv, hEne, _⟩ := mem_filter.mp hEst
        have hEp : E ⊆ pairs5S := mem_powerset.mp (mem_filter.mp hEv).1
        let T := E.biUnion id \ {c}
        have hTimg : T.image (fun j => ({c, j} : Finset (Fin 5))) = E := by
          ext e; simp only [mem_image, T, mem_sdiff, mem_biUnion, id_eq, mem_singleton]; constructor
          · rintro ⟨j, ⟨⟨e', he'E, hje'⟩, hjc⟩, rfl⟩
            have heq : ({c, j} : Finset (Fin 5)) = e' := Finset.eq_of_subset_of_card_le
              (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> [exact hEc e' he'E; exact hje'])
              (by rw [Finset.card_pair (Ne.symm hjc), (mem_filter.mp (hEp he'E)).2])
            rwa [heq]
          · intro heE
            obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (e.erase c).card by
              rw [card_erase_of_mem (hEc e heE), (mem_filter.mp (hEp heE)).2]; omega)
            refine ⟨j, ⟨⟨e, heE, (mem_erase.mp hj).2⟩, (mem_erase.mp hj).1⟩, Finset.eq_of_subset_of_card_le
              (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> [exact hEc e heE; exact (mem_erase.mp hj).2])
              (by rw [Finset.card_pair (mem_erase.mp hj).1.symm, (mem_filter.mp (hEp heE)).2])⟩
        have hTne : T.Nonempty := by
          by_contra hTe; rw [Finset.not_nonempty_iff_eq_empty.mp hTe, Finset.image_empty] at hTimg
          exact hEne.ne_empty hTimg.symm
        exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr fun j hj => mem_erase.mpr ⟨by simpa using (mem_sdiff.mp hj).2, mem_univ j⟩, hTne⟩, hTimg⟩
      · intro T hT; obtain ⟨hTsub, hTne⟩ := mem_filter.mp hT
        have hTsub' : T ⊆ Finset.univ.erase c := mem_powerset.mp hTsub
        have hinj : Set.InjOn (fun j : Fin 5 => ({c, j} : Finset (Fin 5))) T := fun j₁ hj₁ j₂ _ h => by
          dsimp only at h
          have hm : j₁ ∈ ({c, j₂} : Finset (Fin 5)) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left (mem_erase.mp (hTsub' hj₁)).1
        have hbiu : Finset.univ \ (T.image (fun j => ({c, j} : Finset (Fin 5)))).biUnion id = Finset.univ.erase c \ T := by
          ext v; simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_image, id_eq, mem_erase]; constructor
          · intro hv; refine ⟨⟨fun hvc => ?_, trivial⟩, fun hvT => hv ⟨{c, v}, ⟨v, hvT, rfl⟩, by simp⟩⟩
            obtain ⟨j₀, hj₀⟩ := hTne; exact hv ⟨{c, j₀}, ⟨j₀, hj₀, rfl⟩, hvc ▸ by simp⟩
          · rintro ⟨⟨hvc, _⟩, hvT⟩ ⟨_, ⟨j, hjT, rfl⟩, hvj⟩
            simp only [mem_insert, mem_singleton] at hvj; exact hvT ((hvj.resolve_left hvc) ▸ hjT)
        dsimp only [w]; rw [Finset.prod_image hinj, hbiu]
    simp_rw [hstar_c, Finset.sum_filter]; rw [Finset.sum_comm]
    have hcnt : ∀ E ∈ C_star, (∑ c : Fin 5, if ∀ e ∈ E, c ∈ e then w E else 0) =
        w E + if E.card = 1 then w E else 0 := fun E hE => by
      obtain ⟨hEv, hEne, c₀, hc₀⟩ := mem_filter.mp hE
      have hEp : E ⊆ pairs5S := mem_powerset.mp (mem_filter.mp hEv).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hc1 : E.card = 1
      · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1
        have hfilt : (Finset.univ.filter fun c : Fin 5 => ∀ e' ∈ ({e} : Finset (Finset (Fin 5))), c ∈ e') = e := by ext c; simp
        rw [hfilt, (mem_filter.mp (hEp (mem_singleton_self e))).2]; simp [hc1]; ring
      · have hfilt : (Finset.univ.filter fun c : Fin 5 => ∀ e ∈ E, c ∈ e) = {c₀} := by
          ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          refine ⟨fun hc => ?_, fun h => h ▸ hc₀⟩; by_contra hne
          obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp (by have := Finset.card_pos.mpr hEne; omega : 1 < E.card)
          have h1 : e₁ = {c, c₀} := (Finset.eq_of_subset_of_card_le
            (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> [exact hc e₁ he₁; exact hc₀ e₁ he₁])
            (by rw [Finset.card_pair hne, (mem_filter.mp (hEp he₁)).2])).symm
          have h2 : e₂ = {c, c₀} := (Finset.eq_of_subset_of_card_le
            (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> [exact hc e₂ he₂; exact hc₀ e₂ he₂])
            (by rw [Finset.card_pair hne, (mem_filter.mp (hEp he₂)).2])).symm
          exact hne12 (h1.trans h2.symm)
        rw [hfilt, Finset.card_singleton]; simp [hc1]
    rw [Finset.sum_congr rfl hcnt, Finset.sum_add_distrib, ← Finset.sum_filter]
    apply congrArg (fun S => (∑ E ∈ C_star, w E) + ∑ E ∈ S, w E)
    ext E; simp only [C_e1, C_star, mem_filter]
    refine ⟨fun ⟨⟨hEv, _, _⟩, hc1⟩ => ⟨hEv, hc1⟩, fun ⟨hEv, hc1⟩ => ?_⟩
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp ((mem_powerset.mp (mem_filter.mp hEv).1) (mem_singleton_self e))).2]; omega)
    exact ⟨⟨hEv, ⟨e, mem_singleton_self e⟩, ⟨c, fun e' he' => (mem_singleton.mp he') ▸ hc⟩⟩, by simp⟩
  -- Part 3: C_e1 (10 single edges, orbit fiber size 12)
  have hS3 : (1 / 12 : ℝ) * ∑ σ : Equiv.Perm (Fin 5),
      coordVec5 x (edgeVar (σ 0).val (σ 1).val) * sVal (coordVec5 x) (σ 2) * sVal (coordVec5 x) (σ 3) * sVal (coordVec5 x) (σ 4) =
      ∑ E ∈ C_e1, w E := by
    let g3 : Equiv.Perm (Fin 5) → Finset (Finset (Fin 5)) := fun σ => {{σ 0, σ 1}}
    have hterm : ∀ σ : Equiv.Perm (Fin 5),
        coordVec5 x (edgeVar (σ 0).val (σ 1).val) * sVal (coordVec5 x) (σ 2) * sVal (coordVec5 x) (σ 3) * sVal (coordVec5 x) (σ 4) = w (g3 σ) := fun σ => by
      rw [coordVec5_edge x (σ.injective.ne (by decide)), sVal_coordVec5 hx (σ 2), sVal_coordVec5 hx (σ 3), sVal_coordVec5 hx (σ 4)]
      dsimp only [w, g3]
      have hbiu : Finset.univ \ ({{σ 0, σ 1}} : Finset (Finset (Fin 5))).biUnion id = {σ 2, σ 3, σ 4} := by
        ext v; simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_singleton, id_eq, exists_eq_left, mem_insert, not_or]
        have hsurj := σ.apply_symm_apply v; generalize hk : σ.symm v = k; rw [← hsurj, hk]; fin_cases k <;> simp [σ.injective.eq_iff]
      rw [Finset.prod_singleton, hbiu, Finset.prod_insert (by simp [σ.injective.eq_iff]),
          Finset.prod_insert (by simp [σ.injective.eq_iff]), Finset.prod_singleton]; ring
    simp_rw [hterm]
    have hC1card : C_e1.card = 10 := by
      have h1 : C_e1 = pairs5S.image (fun e => ({e} : Finset (Finset (Fin 5)))) := by
        ext E'; simp only [C_e1, validEdgeSets5, mem_filter, mem_powerset, mem_image]; constructor
        · rintro ⟨⟨hsub, _⟩, hc1⟩; obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1; exact ⟨e, hsub (mem_singleton_self e), rfl⟩
        · rintro ⟨e, he, rfl⟩; refine ⟨⟨fun a ha => (mem_singleton.mp ha) ▸ he, fun a ha => ?_⟩, Finset.card_singleton e⟩
          rw [mem_singleton.mp ha]; obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp he).2]; omega)
          exact ⟨v, hv, fun e' he' hne => (hne (mem_singleton.mp he')).elim⟩
      rw [h1, Finset.card_image_of_injective _ Finset.singleton_injective]; decide
    refine sum_perm_orbit_eq g3 C_e1 w 10 12 (by norm_num) hC1card (by norm_num) ?_ ?_ ?_
    · intro σ; simp only [C_e1, validEdgeSets5, g3, mem_filter, mem_powerset, Finset.card_singleton, and_true]
      refine ⟨fun e he => by rw [mem_singleton.mp he]; simp [pairs5S, suppS, Finset.card_pair (σ.injective.ne (show (0 : Fin 5) ≠ 1 by decide))],
        fun e he => by rw [mem_singleton.mp he]; exact ⟨σ 0, by simp, fun e' he' hne => (hne (mem_singleton.mp he')).elim⟩⟩
    · intro τ ρ; ext S; simp only [g3, act5E, mem_image, mem_singleton, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro rfl; exact ⟨{ρ 0, ρ 1}, rfl, by ext z; simp⟩
      · rintro ⟨_, rfl, rfl⟩; ext z; simp
    · intro E hE; obtain ⟨hEv, hc1⟩ := mem_filter.mp hE
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hEv).1) (mem_singleton_self e))).2
      have hrest : (Finset.univ \ ({a, b} : Finset (Fin 5))).card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hab]
      obtain ⟨c, d, e', hcd, hce, hde, hreq⟩ := Finset.card_eq_three.mp hrest
      have hnot : ∀ z ∈ ({c, d, e'} : Finset (Fin 5)), z ≠ a ∧ z ≠ b := fun z hz => by
        have hm : z ∉ ({a, b} : Finset (Fin 5)) := (mem_sdiff.mp (hreq.symm ▸ hz)).2
        simp only [mem_insert, mem_singleton, not_or] at hm; exact hm
      obtain ⟨τ, h0, h1, _, _, _⟩ := exists_perm5_of_distinct hab (hnot c (by simp)).1.symm (hnot d (by simp)).1.symm
        (hnot e' (by simp)).1.symm (hnot c (by simp)).2.symm (hnot d (by simp)).2.symm (hnot e' (by simp)).2.symm hcd hce hde
      exact ⟨τ, by simp [g3, h0, h1]⟩
  -- Part 4: C_m2 (15 disjoint pair matchings, orbit fiber size 8)
  have hS4 : (1 / 8 : ℝ) * ∑ σ : Equiv.Perm (Fin 5),
      coordVec5 x (edgeVar (σ 0).val (σ 1).val) * coordVec5 x (edgeVar (σ 2).val (σ 3).val) * sVal (coordVec5 x) (σ 4) =
      ∑ E ∈ C_m2, w E := by
    let g4 : Equiv.Perm (Fin 5) → Finset (Finset (Fin 5)) := fun σ => {{σ 0, σ 1}, {σ 2, σ 3}}
    have hterm : ∀ σ : Equiv.Perm (Fin 5),
        coordVec5 x (edgeVar (σ 0).val (σ 1).val) * coordVec5 x (edgeVar (σ 2).val (σ 3).val) * sVal (coordVec5 x) (σ 4) = w (g4 σ) := fun σ => by
      rw [coordVec5_edge x (σ.injective.ne (by decide)), coordVec5_edge x (σ.injective.ne (by decide)), sVal_coordVec5 hx (σ 4)]
      dsimp only [w, g4]
      have hne : ({σ 0, σ 1} : Finset (Fin 5)) ≠ {σ 2, σ 3} := fun h => by
        have hm : σ 0 ∈ ({σ 2, σ 3} : Finset (Fin 5)) := h ▸ by simp
        simp only [mem_insert, mem_singleton, σ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
      have hbiu : Finset.univ \ ({{σ 0, σ 1}, {σ 2, σ 3}} : Finset (Finset (Fin 5))).biUnion id = {σ 4} := by
        ext v; simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_insert, mem_singleton, id_eq]
        have hsurj := σ.apply_symm_apply v; generalize hk : σ.symm v = k; rw [← hsurj, hk]; fin_cases k <;> simp [σ.injective.eq_iff]
      rw [Finset.prod_pair hne, hbiu, Finset.prod_singleton]
    simp_rw [hterm]
    have hCm2card : C_m2.card = 15 := by
      let D := pairs5S.sigma (fun e₁ => pairs5S.filter (Disjoint e₁))
      have hDcard : D.card = 30 := by
        rw [Finset.card_sigma]
        have : ∑ e₁ ∈ pairs5S, (pairs5S.filter (Disjoint e₁)).card = 30 := by decide
        exact this
      have hmapsD : ∀ p ∈ D, ({p.1, p.2} : Finset (Finset (Fin 5))) ∈ C_m2 := by
        rintro ⟨e₁, e₂⟩ hp
        obtain ⟨h1, h2f⟩ := mem_sigma.mp hp; obtain ⟨h2, hdisj⟩ := mem_filter.mp h2f
        have hne12 : e₁ ≠ e₂ := fun heq => by
          subst heq
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp h1).2]; omega)
          exact Finset.disjoint_left.mp hdisj hv hv
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun e he => by
            simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption,
          fun e he => ?_⟩, Finset.card_pair hne12, fun a ha b hb hnab => ?_⟩
        · simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl
          · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp h1).2]; omega)
            exact ⟨v, hv, fun e' he' hne => by simp only [mem_insert, mem_singleton] at he'; rcases he' with rfl | rfl; exact (hne rfl).elim; exact Finset.disjoint_left.mp hdisj hv⟩
          · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp h2).2]; omega)
            exact ⟨v, hv, fun e' he' hne => by simp only [mem_insert, mem_singleton] at he'; rcases he' with rfl | rfl; exact Finset.disjoint_right.mp hdisj hv; exact (hne rfl).elim⟩
        · simp only [mem_insert, mem_singleton] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hnab rfl).elim
          · exact hdisj
          · exact hdisj.symm
          · exact (hnab rfl).elim
      have hfib2 : ∀ E ∈ C_m2, (D.filter (fun p => ({p.1, p.2} : Finset (Finset (Fin 5))) = E)).card = 2 := by
        intro E hE; obtain ⟨hEv, hc2, hdisj2⟩ := mem_filter.mp hE
        have hEp : E ⊆ pairs5S := mem_powerset.mp (mem_filter.mp hEv).1
        obtain ⟨e₁, e₂, hne12, rfl⟩ := Finset.card_eq_two.mp hc2
        have h1 : e₁ ∈ pairs5S := hEp (mem_insert_self e₁ _)
        have h2 : e₂ ∈ pairs5S := hEp (mem_insert_of_mem (mem_singleton_self e₂))
        have hd12 : Disjoint e₁ e₂ := hdisj2 e₁ (by simp) e₂ (by simp) hne12
        have heq_f : D.filter (fun p => ({p.1, p.2} : Finset (Finset (Fin 5))) = {e₁, e₂}) = {⟨e₁, e₂⟩, ⟨e₂, e₁⟩} := by
          ext ⟨a, b⟩; simp only [D, mem_filter, mem_sigma, mem_insert, mem_singleton, Sigma.mk.injEq]; constructor
          · rintro ⟨⟨ha, hb, hdab⟩, hpair⟩
            have hma : a ∈ ({e₁, e₂} : Finset (Finset (Fin 5))) := hpair ▸ by simp
            have hmb : b ∈ ({e₁, e₂} : Finset (Finset (Fin 5))) := hpair ▸ by simp
            have hneab : a ≠ b := fun heq => by
              subst heq; obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [(mem_filter.mp ha).2]; omega)
              exact Finset.disjoint_left.mp hdab hv hv
            simp only [mem_insert, mem_singleton] at hma hmb
            rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl
            · exact (hneab rfl).elim
            · exact Or.inl ⟨rfl, heq_of_eq rfl⟩
            · exact Or.inr ⟨rfl, heq_of_eq rfl⟩
            · exact (hneab rfl).elim
          · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
            · cases eq_of_heq h; exact ⟨⟨h1, h2, hd12⟩, rfl⟩
            · cases eq_of_heq h; exact ⟨⟨h2, h1, hd12.symm⟩, Finset.pair_comm _ _⟩
        rw [heq_f, Finset.card_pair (fun h => hne12 (by injection h))]
      have htot := Finset.card_eq_sum_card_fiberwise (f := fun p : (e₁ : Finset (Fin 5)) × Finset (Fin 5) => ({p.1, p.2} : Finset (Finset (Fin 5))))
        (s := D) (t := C_m2) hmapsD
      rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, hDcard] at htot; omega
    refine sum_perm_orbit_eq g4 C_m2 w 15 8 (by norm_num) hCm2card (by norm_num) ?_ ?_ ?_
    · intro σ
      have hne : ({σ 0, σ 1} : Finset (Fin 5)) ≠ {σ 2, σ 3} := fun h => by
        have hm : σ 0 ∈ ({σ 2, σ 3} : Finset (Fin 5)) := h ▸ by simp
        simp only [mem_insert, mem_singleton, σ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
      have hdisj : Disjoint ({σ 0, σ 1} : Finset (Fin 5)) {σ 2, σ 3} := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        simp only [mem_insert, mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> exact absurd (σ.injective h) (by decide)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun e he => ?_, fun e he => ?_⟩,
        Finset.card_pair hne, fun e₁ he₁ e₂ he₂ hne12 => ?_⟩
      · simp only [g4, mem_insert, mem_singleton] at he; rcases he with rfl | rfl
        · simp [pairs5S, suppS, Finset.card_pair (σ.injective.ne (show (0 : Fin 5) ≠ 1 by decide))]
        · simp [pairs5S, suppS, Finset.card_pair (σ.injective.ne (show (2 : Fin 5) ≠ 3 by decide))]
      · simp only [g4, mem_insert, mem_singleton] at he; rcases he with rfl | rfl
        · exact ⟨σ 0, by simp, fun e' he' hne' => by simp only [g4, mem_insert, mem_singleton] at he'; rcases he' with rfl | rfl; exact (hne' rfl).elim; exact Finset.disjoint_left.mp hdisj (by simp)⟩
        · exact ⟨σ 2, by simp, fun e' he' hne' => by simp only [g4, mem_insert, mem_singleton] at he'; rcases he' with rfl | rfl; exact Finset.disjoint_right.mp hdisj (by simp); exact (hne' rfl).elim⟩
      · simp only [g4, mem_insert, mem_singleton] at he₁ he₂; rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact (hne12 rfl).elim
        · exact hdisj
        · exact hdisj.symm
        · exact (hne12 rfl).elim
    · intro τ ρ; ext S; simp only [g4, act5E, mem_image, mem_insert, mem_singleton, Equiv.Perm.coe_mul, Function.comp_apply]; constructor
      · rintro (rfl | rfl)
        · exact ⟨{ρ 0, ρ 1}, Or.inl rfl, by ext z; simp⟩
        · exact ⟨{ρ 2, ρ 3}, Or.inr rfl, by ext z; simp⟩
      · rintro ⟨_, (rfl | rfl), rfl⟩
        · exact Or.inl (by ext z; simp)
        · exact Or.inr (by ext z; simp)
    · intro E hE; obtain ⟨hEv, hc2, hdisj2⟩ := mem_filter.mp hE
      have hEp : E ⊆ pairs5S := mem_powerset.mp (mem_filter.mp hEv).1
      obtain ⟨e₁, e₂, hne12, rfl⟩ := Finset.card_eq_two.mp hc2
      have hdisj12 := hdisj2 e₁ (by simp) e₂ (by simp) hne12
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_filter.mp (hEp (mem_insert_self e₁ _))).2
      obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp (mem_filter.mp (hEp (mem_insert_of_mem (mem_singleton_self e₂)))).2
      have hc4 : ({a, b, c, d} : Finset (Fin 5)).card = 4 := by
        have : ({a, b, c, d} : Finset (Fin 5)) = {a, b} ∪ {c, d} := by
          ext z; simp only [mem_union, mem_insert, mem_singleton]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
            fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp⟩
        rw [this, Finset.card_union_of_disjoint hdisj12, Finset.card_pair hab, Finset.card_pair hcd]
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (show (Finset.univ \ ({a, b, c, d} : Finset (Fin 5))).card = 1 by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc4])
      have hda : a ∉ ({c, d} : Finset (Fin 5)) := Finset.disjoint_left.mp hdisj12 (by simp)
      have hdb : b ∉ ({c, d} : Finset (Fin 5)) := Finset.disjoint_left.mp hdisj12 (by simp)
      have hu_not : u ∉ ({a, b, c, d} : Finset (Fin 5)) := (mem_sdiff.mp (hu_eq ▸ mem_singleton_self u)).2
      simp only [mem_insert, mem_singleton, not_or] at hda hdb hu_not
      obtain ⟨τ, h0, h1, h2, h3, _⟩ := exists_perm5_of_distinct hab hda.1 hda.2 (Ne.symm hu_not.1)
        hdb.1 hdb.2 (Ne.symm hu_not.2.1) hcd (Ne.symm hu_not.2.2.1) (Ne.symm hu_not.2.2.2)
      exact ⟨τ, by simp [g4, h0, h1, h2, h3]⟩
  -- Part 5: C_k2p3 (30 K_2 ⊔ P_3 edge sets, orbit fiber size 4)
  have hS5 : (1 / 4 : ℝ) * ∑ σ : Equiv.Perm (Fin 5),
      coordVec5 x (edgeVar (σ 0).val (σ 1).val) * coordVec5 x (edgeVar (σ 2).val (σ 3).val) * coordVec5 x (edgeVar (σ 2).val (σ 4).val) =
      ∑ E ∈ C_k2p3, w E := by
    let g5 : Equiv.Perm (Fin 5) → Finset (Finset (Fin 5)) := fun σ => {{σ 0, σ 1}, {σ 2, σ 3}, {σ 2, σ 4}}
    have hterm : ∀ σ : Equiv.Perm (Fin 5),
        coordVec5 x (edgeVar (σ 0).val (σ 1).val) * coordVec5 x (edgeVar (σ 2).val (σ 3).val) * coordVec5 x (edgeVar (σ 2).val (σ 4).val) = w (g5 σ) := fun σ => by
      rw [coordVec5_edge x (σ.injective.ne (by decide)), coordVec5_edge x (σ.injective.ne (by decide)), coordVec5_edge x (σ.injective.ne (by decide))]
      dsimp only [w, g5]
      have hne01_23 : ({σ 0, σ 1} : Finset (Fin 5)) ≠ {σ 2, σ 3} := fun h => by
        have hm : σ 0 ∈ ({σ 2, σ 3} : Finset (Fin 5)) := h ▸ by simp
        simp only [mem_insert, mem_singleton, σ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
      have hne01_24 : ({σ 0, σ 1} : Finset (Fin 5)) ≠ {σ 2, σ 4} := fun h => by
        have hm : σ 0 ∈ ({σ 2, σ 4} : Finset (Fin 5)) := h ▸ by simp
        simp only [mem_insert, mem_singleton, σ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
      have hne23_24 : ({σ 2, σ 3} : Finset (Fin 5)) ≠ {σ 2, σ 4} := fun h => by
        have hm : σ 3 ∈ ({σ 2, σ 4} : Finset (Fin 5)) := h ▸ by simp
        simp only [mem_insert, mem_singleton, σ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
      have hbiu : Finset.univ \ ({{σ 0, σ 1}, {σ 2, σ 3}, {σ 2, σ 4}} : Finset (Finset (Fin 5))).biUnion id = ∅ := by
        ext v; simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_insert, mem_singleton, id_eq, notMem_empty, iff_false, not_not]
        have hsurj := σ.apply_symm_apply v; generalize hk : σ.symm v = k; rw [← hsurj, hk]
        fin_cases k
        · exact ⟨{σ 0, σ 1}, Or.inl rfl, by simp⟩
        · exact ⟨{σ 0, σ 1}, Or.inl rfl, by simp⟩
        · exact ⟨{σ 2, σ 3}, Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨{σ 2, σ 3}, Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨{σ 2, σ 4}, Or.inr (Or.inr rfl), by simp⟩
      rw [Finset.prod_insert (by simp [hne01_23, hne01_24]), Finset.prod_pair hne23_24, hbiu, Finset.prod_empty, mul_one]; ring
    simp_rw [hterm]
    -- Every E ∈ C_k2p3 is g5 τ for some τ, and uniquely parameterized by (isolated edge e0 ∈ pairs5S, P_3 center c ∈ univ \ e0)
    have hsurj5 : ∀ E ∈ C_k2p3, ∃ τ : Equiv.Perm (Fin 5), g5 τ = E := by
      intro E hE; obtain ⟨hEv, hc3, hnst⟩ := mem_filter.mp hE
      obtain ⟨hEsub, hEpriv⟩ := mem_filter.mp hEv
      have hEp : E ⊆ pairs5S := mem_powerset.mp hEsub
      choose p hp_in hp_uniq using hEpriv
      let L := E.attach.image (fun e => p e.1 e.2)
      have hLcard : L.card = 3 := by
        rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
          by_contra hne; exact hp_uniq a.1 a.2 b.1 b.2 (Ne.symm hne) (h ▸ hp_in b.1 b.2))), Finset.card_attach, hc3]
      obtain ⟨u, w, huw, hrest_eq⟩ := Finset.card_eq_two.mp (show (Finset.univ \ L).card = 2 by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hLcard])
      have he_other : ∀ (e : Finset (Fin 5)) (he : e ∈ E), e = {p e he, u} ∨ e = {p e he, w} := fun e he => by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (e.erase (p e he)).card by
          rw [card_erase_of_mem (hp_in e he), (mem_filter.mp (hEp he)).2]; omega)
        have hznotL : z ∉ L := fun hzL => by
          obtain ⟨⟨e', he'⟩, _, hpe'⟩ := mem_image.mp hzL
          exact hp_uniq e' he' e he (fun h => (mem_erase.mp hz).1 (by subst h; exact hpe'.symm)) (hpe' ▸ (mem_erase.mp hz).2)
        have hzuw : z = u ∨ z = w := by
          have hm : z ∈ ({u, w} : Finset (Fin 5)) := hrest_eq ▸ mem_sdiff.mpr ⟨mem_univ z, hznotL⟩
          simpa [mem_insert, mem_singleton] using hm
        have heq_pair : e = {p e he, z} := (Finset.eq_of_subset_of_card_le
          (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> [exact hp_in e he; exact (mem_erase.mp hz).2])
          (by rw [Finset.card_pair (mem_erase.mp hz).1.symm, (mem_filter.mp (hEp he)).2])).symm
        rcases hzuw with rfl | rfl <;> [exact Or.inl heq_pair; exact Or.inr heq_pair]
      let Eu := E.filter (fun e => u ∈ e); let Ew := E.filter (fun e => w ∈ e)
      have hEunion : E = Eu ∪ Ew := by
        ext e; simp only [Eu, Ew, mem_union, mem_filter]
        refine ⟨fun he => by rcases he_other e he with h | h <;> [exact Or.inl ⟨he, h ▸ by simp⟩; exact Or.inr ⟨he, h ▸ by simp⟩],
          fun h => h.elim And.left And.left⟩
      have hEdisj : Disjoint Eu Ew := Finset.disjoint_left.mpr fun e h1 h2 => by
        have he := (mem_filter.mp h1).1
        have hp_not_uw : p e he ≠ u ∧ p e he ≠ w := by
          have hpL : p e he ∈ L := mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩
          have hnot : p e he ∉ ({u, w} : Finset (Fin 5)) := fun h => (mem_sdiff.mp (hrest_eq.symm ▸ h)).2 hpL
          simpa [mem_insert, mem_singleton, not_or] using hnot
        rcases he_other e he with h | h
        · have hw_in := (mem_filter.mp h2).2; rw [h] at hw_in; simp only [mem_insert, mem_singleton] at hw_in
          rcases hw_in with h' | h'; exact hp_not_uw.2 h'.symm; exact huw h'.symm
        · have hu_in := (mem_filter.mp h1).2; rw [h] at hu_in; simp only [mem_insert, mem_singleton] at hu_in
          rcases hu_in with h' | h'; exact hp_not_uw.1 h'.symm; exact huw h'
      have hsumc : Eu.card + Ew.card = 3 := by rw [← Finset.card_union_of_disjoint hEdisj, ← hEunion, hc3]
      have hEu_lt3 : Eu.card < 3 := by
        by_contra h
        have hge : E.card ≤ Eu.card := by omega
        have heq : Eu = E := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ E) hge
        exact hnst ⟨u, fun e he => by have hm : e ∈ Eu := heq.symm ▸ he; exact (mem_filter.mp hm).2⟩
      have hEw_lt3 : Ew.card < 3 := by
        by_contra h
        have hge : E.card ≤ Ew.card := by omega
        have heq : Ew = E := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ E) hge
        exact hnst ⟨w, fun e he => by have hm : e ∈ Ew := heq.symm ▸ he; exact (mem_filter.mp hm).2⟩
      have hbuild : ∀ (c₀ c₁ : Fin 5) (A B : Finset (Finset (Fin 5))),
          c₀ ≠ c₁ → Finset.univ \ L = {c₀, c₁} → A = E.filter (fun e => c₀ ∈ e) → B = E.filter (fun e => c₁ ∈ e) →
          A.card = 1 → B.card = 2 → ∃ τ : Equiv.Perm (Fin 5), g5 τ = E := by
        intro c₀ c₁ A B hc01 hrest' hA hB hAc hBc
        obtain ⟨e0, he0eq⟩ := Finset.card_eq_one.mp hAc
        obtain ⟨e1, e2, hne12, he12eq⟩ := Finset.card_eq_two.mp hBc
        have hm0 : e0 ∈ E.filter (fun e => c₀ ∈ e) := hA ▸ he0eq.symm ▸ mem_singleton_self e0
        have hm1 : e1 ∈ E.filter (fun e => c₁ ∈ e) := hB ▸ he12eq.symm ▸ mem_insert_self e1 _
        have hm2 : e2 ∈ E.filter (fun e => c₁ ∈ e) := hB ▸ he12eq.symm ▸ mem_insert_of_mem (mem_singleton_self e2)
        have he0E : e0 ∈ E := (mem_filter.mp hm0).1
        have he1E : e1 ∈ E := (mem_filter.mp hm1).1
        have he2E : e2 ∈ E := (mem_filter.mp hm2).1
        have hc0_e0 : c₀ ∈ e0 := (mem_filter.mp hm0).2
        have hc1_e1 : c₁ ∈ e1 := (mem_filter.mp hm1).2
        have hc1_e2 : c₁ ∈ e2 := (mem_filter.mp hm2).2
        have hp_not_c : ∀ (e : Finset (Fin 5)) (he : e ∈ E), p e he ≠ c₀ ∧ p e he ≠ c₁ := fun e he => by
          have hpL : p e he ∈ L := mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩
          have hnot : p e he ∉ ({c₀, c₁} : Finset (Fin 5)) := fun h => (mem_sdiff.mp (hrest'.symm ▸ h)).2 hpL
          simpa [mem_insert, mem_singleton, not_or] using hnot
        have hne_c01 : ∀ (e : Finset (Fin 5)) (he : e ∈ E), c₀ ∈ e → c₁ ∉ e := fun e he h0 h1 => by
          have heq : e = {c₀, c₁} := (Finset.eq_of_subset_of_card_le
            (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption)
            (by rw [Finset.card_pair hc01, (mem_filter.mp (hEp he)).2])).symm
          have hpin : p e he ∈ ({c₀, c₁} : Finset (Fin 5)) := heq ▸ hp_in e he
          simp only [mem_insert, mem_singleton] at hpin
          rcases hpin with h' | h'; exact (hp_not_c e he).1 h'; exact (hp_not_c e he).2 h'
        have hne01 : e0 ≠ e1 := fun h => hne_c01 e0 he0E hc0_e0 (h ▸ hc1_e1)
        have hne02 : e0 ≠ e2 := fun h => hne_c01 e0 he0E hc0_e0 (h ▸ hc1_e2)
        let v0 := p e0 he0E; let v1 := p e1 he1E; let v2 := p e2 he2E
        have hv01 : v0 ≠ v1 := fun h => by
          change p e0 he0E = p e1 he1E at h
          exact hp_uniq e0 he0E e1 he1E hne01.symm (h ▸ hp_in e1 he1E)
        have hv02 : v0 ≠ v2 := fun h => by
          change p e0 he0E = p e2 he2E at h
          exact hp_uniq e0 he0E e2 he2E hne02.symm (h ▸ hp_in e2 he2E)
        have hv12 : v1 ≠ v2 := fun h => by
          change p e1 he1E = p e2 he2E at h
          exact hp_uniq e1 he1E e2 he2E hne12.symm (h ▸ hp_in e2 he2E)
        obtain ⟨τ, h0, h1, h2, h3, h4⟩ := exists_perm5_of_distinct (hp_not_c e0 he0E).1.symm hc01 (hp_not_c e1 he1E).1.symm
          (hp_not_c e2 he2E).1.symm (hp_not_c e0 he0E).2 hv01 hv02 (hp_not_c e1 he1E).2.symm (hp_not_c e2 he2E).2.symm hv12
        refine ⟨τ, ?_⟩
        have he0_eq : ({c₀, v0} : Finset (Fin 5)) = e0 := Finset.eq_of_subset_of_card_le
          (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> [exact hc0_e0; exact hp_in e0 he0E])
          (by rw [Finset.card_pair (hp_not_c e0 he0E).1.symm, (mem_filter.mp (hEp he0E)).2])
        have he1_eq : ({c₁, v1} : Finset (Fin 5)) = e1 := Finset.eq_of_subset_of_card_le
          (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> [exact hc1_e1; exact hp_in e1 he1E])
          (by rw [Finset.card_pair (hp_not_c e1 he1E).2.symm, (mem_filter.mp (hEp he1E)).2])
        have he2_eq : ({c₁, v2} : Finset (Fin 5)) = e2 := Finset.eq_of_subset_of_card_le
          (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> [exact hc1_e2; exact hp_in e2 he2E])
          (by rw [Finset.card_pair (hp_not_c e2 he2E).2.symm, (mem_filter.mp (hEp he2E)).2])
        change ({{τ 0, τ 1}, {τ 2, τ 3}, {τ 2, τ 4}} : Finset (Finset (Fin 5))) = E
        rw [h0, h1, h2, h3, h4, he0_eq, he1_eq, he2_eq]
        exact Finset.eq_of_subset_of_card_le (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
          (by rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12, hc3])
      rcases (show (Eu.card = 1 ∧ Ew.card = 2) ∨ (Ew.card = 1 ∧ Eu.card = 2) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hbuild u w Eu Ew huw hrest_eq rfl rfl h1 h2
      · exact hbuild w u Ew Eu huw.symm (by rw [hrest_eq, Finset.pair_comm]) rfl rfl h1 h2
    have hCk2p3_card : C_k2p3.card = 30 := by
      let param := pairs5S.sigma (fun e => Finset.univ \ e)
      have hpc : param.card = 30 := by decide
      rw [← hpc]; symm
      refine Finset.card_bij (fun p _ => insert p.1 ((Finset.univ \ (insert p.2 p.1)).image (fun z => ({p.2, z} : Finset (Fin 5))))) ?_ ?_ ?_
      · rintro ⟨e, c⟩ hp
        obtain ⟨he, hc⟩ := mem_sigma.mp hp
        have hcnot : c ∉ e := (mem_sdiff.mp hc).2
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_filter.mp he).2
        have hrem : (Finset.univ \ (insert c ({a, b} : Finset (Fin 5)))).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_insert_of_notMem hcnot, Finset.card_pair hab]
        obtain ⟨d, f, hdf, hreq⟩ := Finset.card_eq_two.mp hrem
        have hnotd : d ∉ insert c ({a, b} : Finset (Fin 5)) := (mem_sdiff.mp (hreq.symm ▸ mem_insert_self d _)).2
        have hnotf : f ∉ insert c ({a, b} : Finset (Fin 5)) := (mem_sdiff.mp (hreq.symm ▸ mem_insert_of_mem (mem_singleton_self f))).2
        simp only [mem_insert, mem_singleton, not_or] at hcnot hnotd hnotf
        obtain ⟨τ, h0, h1, h2, h3, h4⟩ := exists_perm5_of_distinct hab (Ne.symm hcnot.1) (Ne.symm hnotd.2.1) (Ne.symm hnotf.2.1)
          (Ne.symm hcnot.2) (Ne.symm hnotd.2.2) (Ne.symm hnotf.2.2) (Ne.symm hnotd.1) (Ne.symm hnotf.1) hdf
        have heq_g5 : insert ({a, b} : Finset (Fin 5)) ((Finset.univ \ insert c {a, b}).image (fun z => {c, z})) = g5 τ := by
          rw [hreq, Finset.image_insert, Finset.image_singleton, ← h0, ← h1, ← h2, ← h3, ← h4]
        rw [heq_g5]
        have hne01_23 : ({τ 0, τ 1} : Finset (Fin 5)) ≠ {τ 2, τ 3} := fun h => by
          have hm : τ 0 ∈ ({τ 2, τ 3} : Finset (Fin 5)) := h ▸ by simp
          simp only [mem_insert, mem_singleton, τ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
        have hne01_24 : ({τ 0, τ 1} : Finset (Fin 5)) ≠ {τ 2, τ 4} := fun h => by
          have hm : τ 0 ∈ ({τ 2, τ 4} : Finset (Fin 5)) := h ▸ by simp
          simp only [mem_insert, mem_singleton, τ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
        have hne23_24 : ({τ 2, τ 3} : Finset (Fin 5)) ≠ {τ 2, τ 4} := fun h => by
          have hm : τ 3 ∈ ({τ 2, τ 4} : Finset (Fin 5)) := h ▸ by simp
          simp only [mem_insert, mem_singleton, τ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun s hs => ?_, fun s hs => ?_⟩,
          by simp [g5, Finset.card_insert_of_notMem, hne01_23, hne01_24, hne23_24], ?_⟩
        · simp only [g5, mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl | rfl
          · simp [pairs5S, suppS, Finset.card_pair (τ.injective.ne (show (0 : Fin 5) ≠ 1 by decide))]
          · simp [pairs5S, suppS, Finset.card_pair (τ.injective.ne (show (2 : Fin 5) ≠ 3 by decide))]
          · simp [pairs5S, suppS, Finset.card_pair (τ.injective.ne (show (2 : Fin 5) ≠ 4 by decide))]
        · simp only [g5, mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl | rfl
          · exact ⟨τ 0, by simp, fun s' hs' hne => by simp only [g5, mem_insert, mem_singleton] at hs'; rcases hs' with rfl | rfl | rfl; exact (hne rfl).elim; simp [τ.injective.eq_iff]; simp [τ.injective.eq_iff]⟩
          · exact ⟨τ 3, by simp, fun s' hs' hne => by simp only [g5, mem_insert, mem_singleton] at hs'; rcases hs' with rfl | rfl | rfl; simp [τ.injective.eq_iff]; exact (hne rfl).elim; simp [τ.injective.eq_iff]⟩
          · exact ⟨τ 4, by simp, fun s' hs' hne => by simp only [g5, mem_insert, mem_singleton] at hs'; rcases hs' with rfl | rfl | rfl; simp [τ.injective.eq_iff]; simp [τ.injective.eq_iff]; exact (hne rfl).elim⟩
        · rintro ⟨v, hv⟩
          have h1 := hv {τ 0, τ 1} (by simp [g5]); have h2 := hv {τ 2, τ 3} (by simp [g5])
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd (τ.injective h) (by decide)
      · rintro ⟨e₁, c₁⟩ hp₁ ⟨e₂, c₂⟩ hp₂ heq
        have hc1not : c₁ ∉ e₁ := (mem_sdiff.mp (mem_sigma.mp hp₁).2).2
        have hc2not : c₂ ∉ e₂ := (mem_sdiff.mp (mem_sigma.mp hp₂).2).2
        have hc1_uniq : ∀ v : Fin 5,
            ((insert e₁ ((Finset.univ \ insert c₁ e₁).image (fun z => ({c₁, z} : Finset (Fin 5))))).filter (fun s => v ∈ s)).card = 2 → v = c₁ := by
          intro v hcard2
          by_contra hvc1
          have hsub : (insert e₁ ((Finset.univ \ insert c₁ e₁).image (fun z => ({c₁, z} : Finset (Fin 5))))).filter (fun s => v ∈ s) ⊆
              (if v ∈ e₁ then {e₁} else {{c₁, v}}) := by
            intro s hs; obtain ⟨hsin, hvs⟩ := mem_filter.mp hs
            rcases mem_insert.mp hsin with rfl | himg
            · simp [hvs]
            · obtain ⟨z, hz, rfl⟩ := mem_image.mp himg
              have hzv : v = z := by simp only [mem_insert, mem_singleton] at hvs; exact hvs.resolve_left hvc1
              subst hzv; have hvnot : v ∉ e₁ := fun h => (mem_sdiff.mp hz).2 (mem_insert_of_mem h)
              simp [hvnot]
          have hle1 : ((insert e₁ ((Finset.univ \ insert c₁ e₁).image (fun z => ({c₁, z} : Finset (Fin 5))))).filter (fun s => v ∈ s)).card ≤ 1 :=
            le_trans (Finset.card_le_card hsub) (by split_ifs <;> simp)
          omega
        have hc2_deg2 : ((insert e₂ ((Finset.univ \ insert c₂ e₂).image (fun z => ({c₂, z} : Finset (Fin 5))))).filter (fun s => c₂ ∈ s)).card = 2 := by
          have hfilt : (insert e₂ ((Finset.univ \ insert c₂ e₂).image (fun z => ({c₂, z} : Finset (Fin 5))))).filter (fun s => c₂ ∈ s) =
              (Finset.univ \ insert c₂ e₂).image (fun z => ({c₂, z} : Finset (Fin 5))) := by
            ext s; simp only [mem_filter, mem_insert, mem_image]; constructor
            · rintro ⟨rfl | ⟨z, hz, rfl⟩, hc2s⟩; exact (hc2not hc2s).elim; exact ⟨z, hz, rfl⟩
            · rintro ⟨z, hz, rfl⟩; exact ⟨Or.inr ⟨z, hz, rfl⟩, by simp⟩
          rw [hfilt, Finset.card_image_of_injective _ (fun a b h => by
            by_cases ha : a = c₂
            · subst ha; by_cases hb : b = a; exact hb.symm
              have : ({a} : Finset (Fin 5)).card = ({a, b} : Finset (Fin 5)).card := by simpa using congrArg Finset.card h
              rw [Finset.card_singleton, Finset.card_pair (Ne.symm hb)] at this; omega
            · have hm : a ∈ ({c₂, b} : Finset (Fin 5)) := h ▸ by simp
              simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left ha)]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_insert_of_notMem hc2not, (mem_filter.mp (mem_sigma.mp hp₂).1).2]
        have hc12 : c₂ = c₁ := hc1_uniq c₂ (heq ▸ hc2_deg2)
        subst hc12
        have he12 : e₁ = e₂ := by
          have hm1 : e₁ ∈ insert e₂ ((Finset.univ \ insert c₂ e₂).image (fun z => ({c₂, z} : Finset (Fin 5)))) :=
            heq ▸ mem_insert_self e₁ _
          rcases mem_insert.mp hm1 with h | himg; exact h
          obtain ⟨z, _, hze⟩ := mem_image.mp himg
          exact (hc1not (hze ▸ by simp)).elim
        subst he12; rfl
      · intro E hE
        obtain ⟨τ, rfl⟩ := hsurj5 E hE
        refine ⟨⟨{τ 0, τ 1}, τ 2⟩, mem_sigma.mpr ⟨by simp [pairs5S, suppS, Finset.card_pair (τ.injective.ne (show (0 : Fin 5) ≠ 1 by decide))],
          mem_sdiff.mpr ⟨mem_univ _, by simp [τ.injective.eq_iff]⟩⟩, ?_⟩
        have hrem : Finset.univ \ insert (τ 2) ({τ 0, τ 1} : Finset (Fin 5)) = {τ 3, τ 4} := by
          ext v; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
          have hsurj := τ.apply_symm_apply v; generalize hk : τ.symm v = k; rw [← hsurj, hk]
          fin_cases k <;> simp [τ.injective.eq_iff]
        rw [hrem, Finset.image_insert, Finset.image_singleton]
    refine sum_perm_orbit_eq g5 C_k2p3 w 30 4 (by norm_num) hCk2p3_card (by norm_num) ?_ ?_ hsurj5
    · intro σ
      have hne01_23 : ({σ 0, σ 1} : Finset (Fin 5)) ≠ {σ 2, σ 3} := fun h => by
        have hm : σ 0 ∈ ({σ 2, σ 3} : Finset (Fin 5)) := h ▸ by simp
        simp only [mem_insert, mem_singleton, σ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
      have hne01_24 : ({σ 0, σ 1} : Finset (Fin 5)) ≠ {σ 2, σ 4} := fun h => by
        have hm : σ 0 ∈ ({σ 2, σ 4} : Finset (Fin 5)) := h ▸ by simp
        simp only [mem_insert, mem_singleton, σ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
      have hne23_24 : ({σ 2, σ 3} : Finset (Fin 5)) ≠ {σ 2, σ 4} := fun h => by
        have hm : σ 3 ∈ ({σ 2, σ 4} : Finset (Fin 5)) := h ▸ by simp
        simp only [mem_insert, mem_singleton, σ.injective.eq_iff] at hm; rcases hm with h | h <;> exact absurd h (by decide)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun s hs => ?_, fun s hs => ?_⟩,
        by simp [g5, Finset.card_insert_of_notMem, hne01_23, hne01_24, hne23_24], ?_⟩
      · simp only [g5, mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl | rfl
        · simp [pairs5S, suppS, Finset.card_pair (σ.injective.ne (show (0 : Fin 5) ≠ 1 by decide))]
        · simp [pairs5S, suppS, Finset.card_pair (σ.injective.ne (show (2 : Fin 5) ≠ 3 by decide))]
        · simp [pairs5S, suppS, Finset.card_pair (σ.injective.ne (show (2 : Fin 5) ≠ 4 by decide))]
      · simp only [g5, mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl | rfl
        · exact ⟨σ 0, by simp, fun s' hs' hne => by simp only [g5, mem_insert, mem_singleton] at hs'; rcases hs' with rfl | rfl | rfl; exact (hne rfl).elim; simp [σ.injective.eq_iff]; simp [σ.injective.eq_iff]⟩
        · exact ⟨σ 3, by simp, fun s' hs' hne => by simp only [g5, mem_insert, mem_singleton] at hs'; rcases hs' with rfl | rfl | rfl; simp [σ.injective.eq_iff]; exact (hne rfl).elim; simp [σ.injective.eq_iff]⟩
        · exact ⟨σ 4, by simp, fun s' hs' hne => by simp only [g5, mem_insert, mem_singleton] at hs'; rcases hs' with rfl | rfl | rfl; simp [σ.injective.eq_iff]; simp [σ.injective.eq_iff]; exact (hne rfl).elim⟩
      · rintro ⟨v, hv⟩
        have h1 := hv {σ 0, σ 1} (by simp [g5]); have h2 := hv {σ 2, σ 3} (by simp [g5])
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact absurd (σ.injective h) (by decide)
    · intro τ ρ; ext S; simp only [g5, act5E, mem_image, mem_insert, mem_singleton, Equiv.Perm.coe_mul, Function.comp_apply]; constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨{ρ 0, ρ 1}, Or.inl rfl, by ext z; simp⟩
        · exact ⟨{ρ 2, ρ 3}, Or.inr (Or.inl rfl), by ext z; simp⟩
        · exact ⟨{ρ 2, ρ 4}, Or.inr (Or.inr rfl), by ext z; simp⟩
      · rintro ⟨_, (rfl | rfl | rfl), rfl⟩
        · exact Or.inl (by ext z; simp)
        · exact Or.inr (Or.inl (by ext z; simp))
        · exact Or.inr (Or.inr (by ext z; simp))
  unfold PsiEmptyReal
  linarith

end TypeSBase

/-! ### 2. Complement-Graph Dichotomy (`Star` vs `K_3`) & Exact Triple-Cover Lemma S1 -/

section TypeSLemmaS1

/-- Any pairwise-intersecting family of pairs on `Fin 5` is either a star or a triangle `K_3`. -/
private lemma intersecting_pairs5_star_or_K3 {E : Finset (Finset (Fin 5))}
    (hsub : E ⊆ pairs5S) (hint : ∀ e₁ ∈ E, ∀ e₂ ∈ E, (e₁ ∩ e₂).Nonempty) :
    (∃ c : Fin 5, ∀ e ∈ E, c ∈ e) ∨
    (∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ E = {{a, b}, {a, c}, {b, c}}) := by
  by_cases hE0 : E = ∅
  · exact Or.inl ⟨0, fun e he => (notMem_empty e (hE0 ▸ he)).elim⟩
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_filter.mp (hsub he₀)).2
  by_cases ha : ∀ e ∈ E, a ∈ e
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ e ∈ E, b ∈ e
  · exact Or.inl ⟨b, hb⟩
  push Not at ha hb
  obtain ⟨e₁, he₁, ha1⟩ := ha; obtain ⟨e₂, he₂, hb2⟩ := hb
  have hb1 : b ∈ e₁ := by
    obtain ⟨v, hv⟩ := hint e₁ he₁ {a, b} he₀
    obtain ⟨hv1, hv0⟩ := mem_inter.mp hv
    simp only [mem_insert, mem_singleton] at hv0
    exact (hv0.resolve_left fun h => ha1 (h ▸ hv1)) ▸ hv1
  have ha2 : a ∈ e₂ := by
    obtain ⟨v, hv⟩ := hint e₂ he₂ {a, b} he₀
    obtain ⟨hv2, hv0⟩ := mem_inter.mp hv
    simp only [mem_insert, mem_singleton] at hv0
    exact (hv0.resolve_right fun h => hb2 (h ▸ hv2)) ▸ hv2
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (e₁.erase b).card by
    rw [card_erase_of_mem hb1, (mem_filter.mp (hsub he₁)).2]; omega)
  have hcb : c ≠ b := (mem_erase.mp hc).1
  have hc1 : c ∈ e₁ := (mem_erase.mp hc).2
  have hca : c ≠ a := fun h => ha1 (h ▸ hc1)
  have he1_eq : e₁ = {b, c} := (Finset.eq_of_subset_of_card_le
    (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by rw [Finset.card_pair hcb.symm, (mem_filter.mp (hsub he₁)).2])).symm
  have hc2 : c ∈ e₂ := by
    obtain ⟨v, hv⟩ := hint e₂ he₂ e₁ he₁
    obtain ⟨hv2, hv1⟩ := mem_inter.mp hv
    rw [he1_eq] at hv1; simp only [mem_insert, mem_singleton] at hv1
    exact (hv1.resolve_left fun h => hb2 (h ▸ hv2)) ▸ hv2
  have he2_eq : e₂ = {a, c} := (Finset.eq_of_subset_of_card_le
    (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by rw [Finset.card_pair hca.symm, (mem_filter.mp (hsub he₂)).2])).symm
  right; refine ⟨a, b, c, hab, hca.symm, hcb.symm, ?_⟩
  ext e; simp only [mem_insert, mem_singleton]
  constructor
  · intro he
    have hc2e : e.card = 2 := (mem_filter.mp (hsub he)).2
    by_cases hae : a ∈ e
    · obtain ⟨v, hv⟩ := hint e he e₁ he₁
      obtain ⟨hve, hv1⟩ := mem_inter.mp hv; rw [he1_eq] at hv1; simp only [mem_insert, mem_singleton] at hv1
      rcases hv1 with rfl | rfl
      · left; exact (Finset.eq_of_subset_of_card_le (fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hab, hc2e])).symm
      · right; left; exact (Finset.eq_of_subset_of_card_le (fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hca.symm, hc2e])).symm
    · have hbe : b ∈ e := by
        obtain ⟨v, hv⟩ := hint e he {a, b} he₀
        obtain ⟨hve, hv0⟩ := mem_inter.mp hv; simp only [mem_insert, mem_singleton] at hv0
        exact (hv0.resolve_left fun h => hae (h ▸ hve)) ▸ hve
      have hce : c ∈ e := by
        obtain ⟨v, hv⟩ := hint e he e₂ he₂
        obtain ⟨hve, hv2⟩ := mem_inter.mp hv; rw [he2_eq] at hv2; simp only [mem_insert, mem_singleton] at hv2
        exact (hv2.resolve_left fun h => hae (h ▸ hve)) ▸ hve
      right; right; exact (Finset.eq_of_subset_of_card_le (fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hcb.symm, hc2e])).symm
  · rintro (rfl | rfl | rfl)
    · exact he₀
    · exact he2_eq ▸ he₂
    · exact he1_eq ▸ he₁

/-- Basic admissibility consequences for positive triples in `InPr 5`. -/
private lemma InPr5_triple_props {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x) :
    (∀ T ∈ triples5S, 0 < x T → x (Finset.univ \ T) = 0) ∧
    (∀ T₁ ∈ triples5S, ∀ T₂ ∈ triples5S, 0 < x T₁ → 0 < x T₂ →
      ((Finset.univ \ T₁) ∩ (Finset.univ \ T₂)).Nonempty) := by
  have hcomp_pair : ∀ T ∈ triples5S, Finset.univ \ T ∈ pairs5S := fun T hT => by
    have hcard : (Finset.univ \ T).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, (mem_filter.mp hT).2]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by omega⟩, hcard⟩
  refine ⟨fun T hT hpos => ?_, fun T₁ hT₁ T₂ hT₂ hp1 hp2 => ?_⟩
  · have hnn : 0 ≤ x (Finset.univ \ T) := hx.1 _ (mem_filter.mp (hcomp_pair T hT)).1
    by_contra hne
    have hpos' : 0 < x (Finset.univ \ T) := lt_of_le_of_ne hnn (Ne.symm hne)
    have h3 := hx.2.2 {T, Finset.univ \ T} (fun S hS => by
        simp only [mem_insert, mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact ⟨(mem_filter.mp hT).1, hpos⟩
        · exact ⟨(mem_filter.mp (hcomp_pair T hT)).1, hpos'⟩) (fun v _ => by
        by_cases hv : v ∈ T
        · exact mem_biUnion.mpr ⟨T, by simp, hv⟩
        · exact mem_biUnion.mpr ⟨Finset.univ \ T, by simp, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩)
    have hle2 : ({T, Finset.univ \ T} : Finset (Finset (Fin 5))).card ≤ 2 := Finset.card_le_two
    omega
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h3 := hx.2.2 {T₁, T₂} (fun S hS => by
        simp only [mem_insert, mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact ⟨(mem_filter.mp hT₁).1, hp1⟩
        · exact ⟨(mem_filter.mp hT₂).1, hp2⟩) (fun v _ => by
        by_cases hv1 : v ∈ T₁
        · exact mem_biUnion.mpr ⟨T₁, by simp, hv1⟩
        · have hv2 : v ∈ T₂ := by
            by_contra hv2
            have hm : v ∈ (Finset.univ \ T₁) ∩ (Finset.univ \ T₂) :=
              mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hv1⟩, mem_sdiff.mpr ⟨mem_univ v, hv2⟩⟩
            rw [hempty] at hm; exact notMem_empty v hm
          exact mem_biUnion.mpr ⟨T₂, by simp, hv2⟩)
    have hle2 : ({T₁, T₂} : Finset (Finset (Fin 5))).card ≤ 2 := Finset.card_le_two
    omega

set_option maxHeartbeats 2500000 in
/-- **Lemma S1 — Case 1 (Unified Star Faces `∅, K_{1,1}, K_{1,2}, K_{1,3}, K_{1,4}`):**
    If every positive triple in `x ∈ InPr 5` avoids vertex `0`, then
    `Psi (suppS 5) univ x ≥ FUnivReal (coordVec5 x) ≥ 2/5`. -/
private lemma Psi_suppS5_star_ge {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x)
    (hstar : ∀ T ∈ triples5S, 0 < x T → (0 : Fin 5) ∉ T) :
    (52742254384411 / 120000000000000 : ℝ) ≤ Psi (suppS 5) Finset.univ x := by
  let posT : Finset (Finset (Fin 5)) := triples5S.filter (fun T => 0 < x T)
  let compE : Finset (Finset (Fin 5)) := posT.image (fun T => Finset.univ \ T)
  let S_le : Finset (Finset (Fin 5)) := suppS5_le2 \ compE
  let S' : Finset (Finset (Fin 5)) := S_le ∪ posT
  have hcomp_zero : ∀ e ∈ compE, x e = 0 := fun e he => by
    obtain ⟨T, hT, rfl⟩ := mem_image.mp he
    exact (InPr5_triple_props hx).1 T (mem_filter.mp hT).1 (mem_filter.mp hT).2
  have hS'_sub : S' ⊆ suppS 5 := fun A hA => by
    rcases mem_union.mp hA with h1 | h2
    · exact (mem_filter.mp (mem_sdiff.mp h1).1).1
    · exact (mem_filter.mp (mem_filter.mp h2).1).1
  have hS'_zero : ∀ A ∈ suppS 5, A ∉ S' → x A = 0 := fun A hA hAnot => by
    by_cases hle2 : A.card ≤ 2
    · have hAin : A ∈ suppS5_le2 := mem_filter.mpr ⟨hA, hle2⟩
      have hAc : A ∈ compE := by
        by_contra hc; exact hAnot (mem_union_left _ (mem_sdiff.mpr ⟨hAin, hc⟩))
      exact hcomp_zero A hAc
    · have hc3 : A.card = 3 := by have := (mem_filter.mp hA).2; omega
      have hAt : A ∈ triples5S := mem_filter.mpr ⟨hA, hc3⟩
      have hnotpos : ¬ 0 < x A := fun hpos => hAnot (mem_union_right _ (mem_filter.mpr ⟨hAt, hpos⟩))
      exact le_antisymm (not_lt.mp hnotpos) (hx.1 A hA)
  rw [Psi_eq_of_zero hS'_sub hS'_zero]
  have hdisj_Sle_posT : Disjoint S_le posT := Finset.disjoint_left.mpr fun A h1 h2 => by
    have c1 := (mem_filter.mp (mem_sdiff.mp h1).1).2
    have c2 := (mem_filter.mp (mem_filter.mp h2).1).2; omega
  -- Every T ∈ posT is `univ \ {0, k}` for a unique `k ∈ univ.erase 0`
  have hT_form : ∀ T ∈ posT, ∃ k : Fin 5, k ≠ 0 ∧ T = Finset.univ \ {0, k} := fun T hT => by
    have hT3 : T ∈ triples5S := (mem_filter.mp hT).1
    have h0not : (0 : Fin 5) ∉ T := hstar T hT3 (mem_filter.mp hT).2
    have hcard : (Finset.univ \ T).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, (mem_filter.mp hT3).2]
    have h0in : (0 : Fin 5) ∈ Finset.univ \ T := mem_sdiff.mpr ⟨mem_univ 0, h0not⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ \ T).erase 0).card by
      rw [card_erase_of_mem h0in, hcard]; omega)
    have hk0 : k ≠ 0 := (mem_erase.mp hk).1
    have hkin : k ∈ Finset.univ \ T := (mem_erase.mp hk).2
    have hcomp_eq : Finset.univ \ T = {0, k} := (Finset.eq_of_subset_of_card_le
      (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hk0.symm, hcard])).symm
    refine ⟨k, hk0, ?_⟩
    ext v; simp only [mem_sdiff, mem_univ, true_and]
    rw [← hcomp_eq, mem_sdiff]; simp
  have hposT_card : posT.card ≤ 4 := by
    have hsub : posT ⊆ (Finset.univ.erase (0 : Fin 5)).image (fun k => Finset.univ \ ({0, k} : Finset (Fin 5))) := by
      intro T hT; obtain ⟨k, hk0, rfl⟩ := hT_form T hT
      exact mem_image.mpr ⟨k, mem_erase.mpr ⟨hk0, mem_univ k⟩, rfl⟩
    calc posT.card ≤ ((Finset.univ.erase (0 : Fin 5)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase (0 : Fin 5)).card := Finset.card_image_le
      _ = 4 := by decide
  -- Partition minimalCovers S' univ by |P ∩ posT| ∈ {0, 1, 2}
  let MC := minimalCovers S' Finset.univ
  let M0 := MC.filter (fun P => (P ∩ posT).card = 0)
  let M1 := MC.filter (fun P => (P ∩ posT).card = 1)
  let M2 := MC.filter (fun P => (P ∩ posT).card = 2)
  have hMC_part : MC = M0 ∪ M1 ∪ M2 := by
    ext P; simp only [M0, M1, M2, mem_union, mem_filter]
    constructor
    · intro hP
      have hle2 : (P ∩ posT).card ≤ 2 := by
        by_contra hgt2
        have hge3 : 3 ≤ (P ∩ posT).card := by omega
        obtain ⟨T₁, hT₁, T₂, hT₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (P ∩ posT).card)
        have hpos3 : 0 < ((P ∩ posT) \ {T₁, T₂}).card := by
          have : ({T₁, T₂} : Finset (Finset (Fin 5))) ⊆ P ∩ posT := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr this, Finset.card_pair hne12]; omega
        obtain ⟨T₃, hT₃⟩ := Finset.card_pos.mp hpos3
        have hT₃in : T₃ ∈ P ∩ posT := (mem_sdiff.mp hT₃).1
        have hT₃ne : T₃ ≠ T₁ ∧ T₃ ≠ T₂ := by
          have h := (mem_sdiff.mp hT₃).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        obtain ⟨k₁, hk1, hT1eq⟩ := hT_form T₁ (mem_inter.mp hT₁).2
        obtain ⟨k₂, hk2, hT2eq⟩ := hT_form T₂ (mem_inter.mp hT₂).2
        have hk12 : k₁ ≠ k₂ := fun h => hne12 (by rw [hT1eq, hT2eq, h])
        obtain ⟨v, _, hv3, hvuniq⟩ := (isMinimalCover_iff_private.mp hP).2.2 T₃ (mem_inter.mp hT₃in).1
        have hv0 : v ≠ 0 := fun h => hstar T₃ (mem_filter.mp (mem_inter.mp hT₃in).2).1
          (mem_filter.mp (mem_inter.mp hT₃in).2).2 (h ▸ hv3)
        by_cases hvk1 : v = k₁
        · exact hvuniq T₂ (mem_inter.mp hT₂).1 hT₃ne.2.symm (by rw [hT2eq]; simp [hvk1, hk1, hk12])
        · exact hvuniq T₁ (mem_inter.mp hT₁).1 hT₃ne.1.symm (by rw [hT1eq]; simp [hv0, hvk1])
      rcases (show (P ∩ posT).card = 0 ∨ (P ∩ posT).card = 1 ∨ (P ∩ posT).card = 2 by omega) with h | h | h
      · exact Or.inl (Or.inl ⟨hP, h⟩)
      · exact Or.inl (Or.inr ⟨hP, h⟩)
      · exact Or.inr ⟨hP, h⟩
    · rintro ((⟨hP, _⟩ | ⟨hP, _⟩) | ⟨hP, _⟩) <;> exact hP
  have hd01 : Disjoint M0 M1 := Finset.disjoint_left.mpr fun P h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hd012 : Disjoint (M0 ∪ M1) M2 := Finset.disjoint_left.mpr fun P h1 h2 => by
    have c2 := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
  unfold Psi
  change ∑ P ∈ MC, ∏ A ∈ P, x A ≥ _
  rw [hMC_part, Finset.sum_union hd012, Finset.sum_union hd01]
  -- Sum over M0 = PsiEmptyReal (coordVec5 x)
  have hM0 : ∑ P ∈ M0, ∏ A ∈ P, x A = PsiEmptyReal (coordVec5 x) := by
    have hM0_eq : M0 = minimalCovers S_le Finset.univ := by
      ext P; simp only [M0, MC, mem_filter, isMinimalCover_iff_private, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem, mem_inter]
      constructor
      · rintro ⟨⟨hsub, hcov, hpriv⟩, hno⟩
        refine ⟨fun A hA => (mem_union.mp (hsub hA)).resolve_right fun h => hno A ⟨hA, h⟩, hcov, hpriv⟩
      · rintro ⟨hsub, hcov, hpriv⟩
        refine ⟨⟨fun A hA => mem_union_left _ (hsub hA), hcov, hpriv⟩,
          fun A ⟨hAP, hAt⟩ => Finset.disjoint_left.mp hdisj_Sle_posT (hsub hAP) hAt⟩
    rw [hM0_eq]
    change Psi S_le Finset.univ x = PsiEmptyReal (coordVec5 x)
    rw [← Psi_eq_of_zero (S := suppS5_le2) (S' := S_le) Finset.sdiff_subset
      (fun A hA hAnot => hcomp_zero A (by by_contra hc; exact hAnot (mem_sdiff.mpr ⟨hA, hc⟩)))]
    exact Psi_le2_eq_PsiEmptyReal hx
  -- Helper: sum of S_le sets containing 0 is 1
  let L0 := S_le.filter (fun A => (0 : Fin 5) ∈ A)
  have hL0_sum : ∑ A ∈ L0, x A = 1 := by
    have hsub : L0 ⊆ (suppS 5).filter (fun S => (0 : Fin 5) ∈ S) := fun A hA =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hA).1).1).1, (mem_filter.mp hA).2⟩
    rw [← hx.2.1 0]
    refine Finset.sum_subset hsub fun A hA hAnot => ?_
    obtain ⟨hA5, h0A⟩ := mem_filter.mp hA
    by_cases hle2 : A.card ≤ 2
    · have hAc : A ∈ compE := by
        by_contra hc; exact hAnot (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hA5, hle2⟩, hc⟩, h0A⟩)
      exact hcomp_zero A hAc
    · have hc3 : A.card = 3 := by have := (mem_filter.mp hA5).2; omega
      have hnotpos : ¬ 0 < x A := fun hp => hstar A (mem_filter.mpr ⟨hA5, hc3⟩) hp h0A
      exact le_antisymm (not_lt.mp hnotpos) (hx.1 A hA5)
  -- Helper: for any T ∈ posT with missing vertex k ≠ 0, no A ∈ L0 contains k, and sum of S_le sets containing k is 1 - ∑_{T' ∈ posT.erase T} x T'
  have hL0_not_k : ∀ T ∈ posT, ∀ k : Fin 5, k ≠ 0 → T = Finset.univ \ {0, k} → ∀ A ∈ L0, k ∉ A := by
    intro T hT k hk0 hTeq A hA hkA
    obtain ⟨hASle, h0A⟩ := mem_filter.mp hA
    have hAle2 := mem_sdiff.mp hASle
    have hAcard : A.card ≤ 2 := (mem_filter.mp hAle2.1).2
    have hAeq : A = {0, k} := (Finset.eq_of_subset_of_card_le
      (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hk0.symm]; exact hAcard)).symm
    have h0k_in : ({0, k} : Finset (Fin 5)) ∈ compE := by
      refine mem_image.mpr ⟨T, hT, ?_⟩; rw [hTeq]; ext v; simp
    exact hAle2.2 (hAeq ▸ h0k_in)
  have hLk_sum : ∀ T ∈ posT, ∀ k : Fin 5, k ≠ 0 → T = Finset.univ \ {0, k} →
      ∑ A ∈ S_le.filter (fun A => k ∈ A), x A = 1 - ∑ T' ∈ posT.erase T, x T' := by
    intro T hT k hk0 hTeq
    let F := (suppS 5).filter (fun S => k ∈ S)
    let Lk := S_le.filter (fun A => k ∈ A)
    have hdisj : Disjoint Lk (posT.erase T) := Finset.disjoint_left.mpr fun A h1 h2 =>
      Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp h1).1 (mem_erase.mp h2).2
    have hsub : Lk ∪ posT.erase T ⊆ F := by
      intro A hA; rcases mem_union.mp hA with h1 | h2
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1, (mem_filter.mp h1).2⟩
      · obtain ⟨hne, hAt⟩ := mem_erase.mp h2
        obtain ⟨j, hj0, hAeq⟩ := hT_form A hAt
        have hjk : j ≠ k := fun h => hne (by rw [hAeq, hTeq, h])
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hAt).1).1, by rw [hAeq]; simp [hk0, hjk.symm]⟩
    have hsum_eq : ∑ A ∈ Lk ∪ posT.erase T, x A = ∑ A ∈ F, x A := by
      refine Finset.sum_subset hsub fun A hA hAnot => ?_
      obtain ⟨hA5, hkA⟩ := mem_filter.mp hA
      by_cases hle2 : A.card ≤ 2
      · have hAc : A ∈ compE := by
          by_contra hc; exact hAnot (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hA5, hle2⟩, hc⟩, hkA⟩))
        exact hcomp_zero A hAc
      · have hc3 : A.card = 3 := by have := (mem_filter.mp hA5).2; omega
        have hnotpos : ¬ 0 < x A := fun hp => by
          have hAt : A ∈ posT := mem_filter.mpr ⟨mem_filter.mpr ⟨hA5, hc3⟩, hp⟩
          have hneT : A ≠ T := fun h => by subst h; rw [hTeq] at hkA; simp at hkA
          exact hAnot (mem_union_right _ (mem_erase.mpr ⟨hneT, hAt⟩))
        exact le_antisymm (not_lt.mp hnotpos) (hx.1 A hA5)
    rw [Finset.sum_union hdisj] at hsum_eq
    have hF1 : ∑ A ∈ F, x A = 1 := hx.2.1 k
    linarith
  -- Sum over M1 = ∑ T ∈ posT, x T * (1 - ∑ T' ∈ posT.erase T, x T')
  have hM1 : ∑ P ∈ M1, ∏ A ∈ P, x A = ∑ T ∈ posT, x T * (1 - ∑ T' ∈ posT.erase T, x T') := by
    have hM1_fib : ∑ P ∈ M1, ∏ A ∈ P, x A =
        ∑ T ∈ posT, ∑ P ∈ M1.filter (fun P => P ∩ posT = {T}), ∏ A ∈ P, x A := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext P; simp only [mem_biUnion, mem_filter]
        constructor
        · intro hP; obtain ⟨T, hTeq⟩ := Finset.card_eq_one.mp (mem_filter.mp hP).2
          have hTpos : T ∈ posT := (mem_inter.mp (hTeq.symm ▸ mem_singleton_self T)).2
          exact ⟨T, hTpos, hP, hTeq⟩
        · rintro ⟨_, _, hP, _⟩; exact hP
      · intro T₁ _ T₂ _ hne; exact Finset.disjoint_left.mpr fun P h1 h2 =>
          hne (Finset.singleton_injective ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    rw [hM1_fib]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨k, hk0, hTeq⟩ := hT_form T hT
    let Lk := S_le.filter (fun A => k ∈ A)
    have h0_not_Lk : ∀ A ∈ Lk, (0 : Fin 5) ∉ A := fun A hA h0A =>
      hL0_not_k T hT k hk0 hTeq A (mem_filter.mpr ⟨(mem_filter.mp hA).1, h0A⟩) (mem_filter.mp hA).2
    have hbij1 : ∑ P ∈ M1.filter (fun P => P ∩ posT = {T}), ∏ A ∈ P, x A =
        ∑ p ∈ L0 ×ˢ Lk, x T * (x p.1 * x p.2) := by
      symm
      refine Finset.sum_bij (fun p _ => ({T, p.1, p.2} : Finset (Finset (Fin 5)))) ?_ ?_ ?_ ?_
      · rintro ⟨A₀, Ak⟩ hp
        obtain ⟨hA0, hAk⟩ := mem_product.mp hp
        have hA0_Sle := (mem_filter.mp hA0).1; have hAk_Sle := (mem_filter.mp hAk).1
        have h0A0 := (mem_filter.mp hA0).2; have hkAk := (mem_filter.mp hAk).2
        have hk_not_A0 : k ∉ A₀ := hL0_not_k T hT k hk0 hTeq A₀ hA0
        have h0_not_Ak : (0 : Fin 5) ∉ Ak := h0_not_Lk Ak hAk
        have hA0_ne_Ak : A₀ ≠ Ak := fun h => h0_not_Ak (h ▸ h0A0)
        have hT_ne_A0 : T ≠ A₀ := fun h => Finset.disjoint_left.mp hdisj_Sle_posT hA0_Sle (h ▸ hT)
        have hT_ne_Ak : T ≠ Ak := fun h => Finset.disjoint_left.mp hdisj_Sle_posT hAk_Sle (h ▸ hT)
        have hTpriv : ∃ v ∈ T, v ∉ A₀ ∧ v ∉ Ak := by
          have h1 : (A₀ ∩ T).card ≤ 1 := by
            have hA0c : A₀.card ≤ 2 := (mem_filter.mp (mem_sdiff.mp hA0_Sle).1).2
            have hsub : A₀ ∩ T ⊆ A₀.erase 0 := fun z hz =>
              mem_erase.mpr ⟨fun h0 => by have := (mem_inter.mp hz).2; rw [hTeq, h0] at this; simp at this, (mem_inter.mp hz).1⟩
            calc (A₀ ∩ T).card ≤ (A₀.erase 0).card := Finset.card_le_card hsub
              _ = A₀.card - 1 := Finset.card_erase_of_mem h0A0
              _ ≤ 1 := by omega
          have h2 : (Ak ∩ T).card ≤ 1 := by
            have hAkc : Ak.card ≤ 2 := (mem_filter.mp (mem_sdiff.mp hAk_Sle).1).2
            have hsub : Ak ∩ T ⊆ Ak.erase k := fun z hz =>
              mem_erase.mpr ⟨fun hk => by have := (mem_inter.mp hz).2; rw [hTeq, hk] at this; simp at this, (mem_inter.mp hz).1⟩
            calc (Ak ∩ T).card ≤ (Ak.erase k).card := Finset.card_le_card hsub
              _ = Ak.card - 1 := Finset.card_erase_of_mem hkAk
              _ ≤ 1 := by omega
          have hTcard : T.card = 3 := (mem_filter.mp (mem_filter.mp hT).1).2
          have hpos : 0 < (T \ (A₀ ∪ Ak)).card := by
            have hle : (T ∩ (A₀ ∪ Ak)).card ≤ 2 := by
              rw [Finset.inter_union_distrib_left]
              calc (T ∩ A₀ ∪ T ∩ Ak).card ≤ (T ∩ A₀).card + (T ∩ Ak).card := Finset.card_union_le _ _
                _ = (A₀ ∩ T).card + (Ak ∩ T).card := by rw [Finset.inter_comm T A₀, Finset.inter_comm T Ak]
                _ ≤ 2 := by omega
            rw [Finset.card_sdiff, Finset.inter_comm]; omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          have hvs := mem_sdiff.mp hv
          exact ⟨v, hvs.1, fun h => hvs.2 (mem_union_left _ h), fun h => hvs.2 (mem_union_right _ h)⟩
        have hinter : ({T, A₀, Ak} : Finset (Finset (Fin 5))) ∩ posT = {T} := by
          ext S; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with rfl | rfl | rfl; rfl; exact (Finset.disjoint_left.mp hdisj_Sle_posT hA0_Sle h2).elim; exact (Finset.disjoint_left.mp hdisj_Sle_posT hAk_Sle h2).elim,
            fun h => by subst h; exact ⟨Or.inl rfl, hT⟩⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨isMinimalCover_iff_private.mpr ⟨?_, ?_, ?_⟩, by rw [hinter, Finset.card_singleton]⟩, hinter⟩
        · intro S hS; simp only [mem_insert, mem_singleton] at hS
          rcases hS with rfl | rfl | rfl
          · exact mem_union_right _ hT
          · exact mem_union_left _ hA0_Sle
          · exact mem_union_left _ hAk_Sle
        · intro v _
          by_cases hv0 : v = 0; · exact ⟨A₀, by simp, hv0 ▸ h0A0⟩
          by_cases hvk : v = k; · exact ⟨Ak, by simp, hvk ▸ hkAk⟩
          exact ⟨T, by simp, by rw [hTeq]; simp [hv0, hvk]⟩
        · intro S hS; simp only [mem_insert, mem_singleton] at hS
          rcases hS with rfl | rfl | rfl
          · obtain ⟨v, hvT, hv0, hvk⟩ := hTpriv
            refine ⟨v, mem_univ v, hvT, fun B hB hne => ?_⟩
            simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl; exact (hne rfl).elim; exact hv0; exact hvk
          · refine ⟨0, mem_univ 0, h0A0, fun B hB hne => ?_⟩
            simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl
            · rw [hTeq]; simp
            · exact (hne rfl).elim
            · exact h0_not_Ak
          · refine ⟨k, mem_univ k, hkAk, fun B hB hne => ?_⟩
            simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl
            · rw [hTeq]; simp
            · exact hk_not_A0
            · exact (hne rfl).elim
      · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
        obtain ⟨hA1, hB1⟩ := mem_product.mp hp₁; obtain ⟨hA2, hB2⟩ := mem_product.mp hp₂
        have hAeq : A₁ = A₂ := by
          have hm : A₁ ∈ ({T, A₂, B₂} : Finset (Finset (Fin 5))) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact (Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp hA1).1 (h ▸ hT)).elim
          · exact h
          · exact (h0_not_Lk B₂ hB2 (h ▸ (mem_filter.mp hA1).2)).elim
        have hBeq : B₁ = B₂ := by
          have hm : B₁ ∈ ({T, A₂, B₂} : Finset (Finset (Fin 5))) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact (Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp hB1).1 (h ▸ hT)).elim
          · exact (hL0_not_k T hT k hk0 hTeq A₂ hA2 (h ▸ (mem_filter.mp hB1).2)).elim
          · exact h
        exact Prod.ext hAeq hBeq
      · intro P hP
        obtain ⟨hPm1, hinter⟩ := mem_filter.mp hP
        obtain ⟨hPsub, hPcov, hPpriv⟩ := isMinimalCover_iff_private.mp (mem_filter.mp hPm1).1
        have hTP : T ∈ P := (mem_inter.mp (hinter.symm ▸ mem_singleton_self T)).1
        obtain ⟨A₀, hA0P, h0A0⟩ := hPcov 0 (mem_univ 0)
        obtain ⟨Ak, hAkP, hkAk⟩ := hPcov k (mem_univ k)
        have hA0_notT : A₀ ∉ posT := fun h => by
          have h1 : A₀ = T := mem_singleton.mp (hinter ▸ mem_inter.mpr ⟨hA0P, h⟩)
          rw [h1, hTeq] at h0A0; simp at h0A0
        have hAk_notT : Ak ∉ posT := fun h => by
          have h1 : Ak = T := mem_singleton.mp (hinter ▸ mem_inter.mpr ⟨hAkP, h⟩)
          rw [h1, hTeq] at hkAk; simp at hkAk
        have hA0_L0 : A₀ ∈ L0 := mem_filter.mpr ⟨(mem_union.mp (hPsub hA0P)).resolve_right hA0_notT, h0A0⟩
        have hAk_Lk : Ak ∈ Lk := mem_filter.mpr ⟨(mem_union.mp (hPsub hAkP)).resolve_right hAk_notT, hkAk⟩
        refine ⟨(A₀, Ak), mem_product.mpr ⟨hA0_L0, hAk_Lk⟩, ?_⟩
        apply Finset.Subset.antisymm
        · intro S hS; simp only [mem_insert, mem_singleton] at hS; rcases hS with rfl | rfl | rfl <;> assumption
        · intro S hSP; by_contra hSnot; simp only [mem_insert, mem_singleton, not_or] at hSnot
          obtain ⟨v, _, hvS, hvuniq⟩ := hPpriv S hSP
          by_cases hv0 : v = 0; · exact hvuniq A₀ hA0P (Ne.symm hSnot.2.1) (hv0 ▸ h0A0)
          by_cases hvk : v = k; · exact hvuniq Ak hAkP (Ne.symm hSnot.2.2) (hvk ▸ hkAk)
          exact hvuniq T hTP (Ne.symm hSnot.1) (by rw [hTeq]; simp [hv0, hvk])
      · rintro ⟨A₀, Ak⟩ hp; obtain ⟨hA0, hAk⟩ := mem_product.mp hp
        have hA0_ne_Ak : A₀ ≠ Ak := fun h => h0_not_Lk Ak hAk (h ▸ (mem_filter.mp hA0).2)
        have hT_ne_A0 : T ≠ A₀ := fun h => Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp hA0).1 (h ▸ hT)
        have hT_ne_Ak : T ≠ Ak := fun h => Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp hAk).1 (h ▸ hT)
        rw [Finset.prod_insert (by simp [hT_ne_A0, hT_ne_Ak]), Finset.prod_pair hA0_ne_Ak]
    rw [hbij1, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hL0_sum, hLk_sum T hT k hk0 hTeq]; ring
  -- Sum over M2 = ∑ Q ∈ posT.powersetCard 2, ∏ T ∈ Q, x T
  have hM2 : ∑ P ∈ M2, ∏ A ∈ P, x A = ∑ Q ∈ posT.powersetCard 2, ∏ T ∈ Q, x T := by
    have hbij2 : ∑ P ∈ M2, ∏ A ∈ P, x A =
        ∑ p ∈ posT.powersetCard 2 ×ˢ L0, (∏ T ∈ p.1, x T) * x p.2 := by
      symm
      refine Finset.sum_bij (fun p _ => insert p.2 p.1) ?_ ?_ ?_ ?_
      · rintro ⟨Q, A₀⟩ hp; obtain ⟨hQ, hA0⟩ := mem_product.mp hp
        obtain ⟨hQsub, hQc2⟩ := mem_powersetCard.mp hQ
        obtain ⟨T₁, T₂, hne12, rfl⟩ := Finset.card_eq_two.mp hQc2
        obtain ⟨k₁, hk1, hT1eq⟩ := hT_form T₁ (hQsub (mem_insert_self T₁ _))
        obtain ⟨k₂, hk2, hT2eq⟩ := hT_form T₂ (hQsub (mem_insert_of_mem (mem_singleton_self T₂)))
        have hk12 : k₁ ≠ k₂ := fun h => hne12 (by rw [hT1eq, hT2eq, h])
        have hA0_Sle := (mem_filter.mp hA0).1; have h0A0 := (mem_filter.mp hA0).2
        have hk1_not : k₁ ∉ A₀ := hL0_not_k T₁ (hQsub (mem_insert_self T₁ _)) k₁ hk1 hT1eq A₀ hA0
        have hk2_not : k₂ ∉ A₀ := hL0_not_k T₂ (hQsub (mem_insert_of_mem (mem_singleton_self T₂))) k₂ hk2 hT2eq A₀ hA0
        have hA0_notQ : A₀ ∉ ({T₁, T₂} : Finset (Finset (Fin 5))) := fun h =>
          Finset.disjoint_left.mp hdisj_Sle_posT hA0_Sle (hQsub h)
        have hinter : (insert A₀ ({T₁, T₂} : Finset (Finset (Fin 5)))) ∩ posT = {T₁, T₂} := by
          ext S; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h => Finset.disjoint_left.mp hdisj_Sle_posT (h ▸ hA0_Sle) h2,
            fun h => ⟨Or.inr h, hQsub (by simpa using h)⟩⟩
        refine mem_filter.mpr ⟨isMinimalCover_iff_private.mpr ⟨?_, ?_, ?_⟩, by rw [hinter, Finset.card_pair hne12]⟩
        · intro S hS; rcases mem_insert.mp hS with rfl | hSQ
          · exact mem_union_left _ hA0_Sle
          · exact mem_union_right _ (hQsub hSQ)
        · intro v _
          by_cases hv0 : v = 0; · exact ⟨A₀, mem_insert_self _ _, hv0 ▸ h0A0⟩
          by_cases hvk1 : v = k₁; · exact ⟨T₂, by simp, by rw [hT2eq]; simp [hvk1, hk1, hk12]⟩
          exact ⟨T₁, by simp, by rw [hT1eq]; simp [hv0, hvk1]⟩
        · intro S hS; simp only [mem_insert, mem_singleton] at hS
          rcases hS with rfl | rfl | rfl
          · refine ⟨0, mem_univ 0, h0A0, fun B hB hne => ?_⟩
            simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl
            · exact (hne rfl).elim
            · rw [hT1eq]; simp
            · rw [hT2eq]; simp
          · refine ⟨k₂, mem_univ k₂, by rw [hT1eq]; simp [hk2, hk12.symm], fun B hB hne => ?_⟩
            simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl
            · exact hk2_not
            · exact (hne rfl).elim
            · rw [hT2eq]; simp
          · refine ⟨k₁, mem_univ k₁, by rw [hT2eq]; simp [hk1, hk12], fun B hB hne => ?_⟩
            simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl
            · exact hk1_not
            · rw [hT1eq]; simp
            · exact (hne rfl).elim
      · rintro ⟨Q₁, A₁⟩ hp₁ ⟨Q₂, A₂⟩ hp₂ heq
        obtain ⟨hQ1, hA1⟩ := mem_product.mp hp₁; obtain ⟨hQ2, hA2⟩ := mem_product.mp hp₂
        have hQ1sub := (mem_powersetCard.mp hQ1).1; have hQ2sub := (mem_powersetCard.mp hQ2).1
        have hAeq : A₁ = A₂ := by
          have hm : A₁ ∈ insert A₂ Q₂ := heq ▸ mem_insert_self A₁ Q₁
          exact (mem_insert.mp hm).resolve_right fun h =>
            Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp hA1).1 (hQ2sub h)
        subst hAeq
        have hQeq : Q₁ = Q₂ := by
          ext S; constructor <;> intro hS
          · have hm : S ∈ insert A₁ Q₂ := heq ▸ mem_insert_of_mem hS
            exact (mem_insert.mp hm).resolve_left fun h =>
              Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp hA1).1 (h ▸ hQ1sub hS)
          · have hm : S ∈ insert A₁ Q₁ := heq.symm ▸ mem_insert_of_mem hS
            exact (mem_insert.mp hm).resolve_left fun h =>
              Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp hA1).1 (h ▸ hQ2sub hS)
        exact Prod.ext hQeq rfl
      · intro P hP
        obtain ⟨hPmc, hc2⟩ := mem_filter.mp hP
        obtain ⟨hPsub, hPcov, hPpriv⟩ := isMinimalCover_iff_private.mp hPmc
        let Q := P ∩ posT
        obtain ⟨T₁, T₂, hne12, hQeq⟩ := Finset.card_eq_two.mp hc2
        have hT1P : T₁ ∈ P := (mem_inter.mp (hQeq.symm ▸ mem_insert_self T₁ _)).1
        have hT2P : T₂ ∈ P := (mem_inter.mp (hQeq.symm ▸ mem_insert_of_mem (mem_singleton_self T₂))).1
        obtain ⟨k₁, hk1, hT1eq⟩ := hT_form T₁ (mem_inter.mp (hQeq.symm ▸ mem_insert_self T₁ _)).2
        obtain ⟨k₂, hk2, hT2eq⟩ := hT_form T₂ (mem_inter.mp (hQeq.symm ▸ mem_insert_of_mem (mem_singleton_self T₂))).2
        have hk12 : k₁ ≠ k₂ := fun h => hne12 (by rw [hT1eq, hT2eq, h])
        obtain ⟨A₀, hA0P, h0A0⟩ := hPcov 0 (mem_univ 0)
        have hA0_notT : A₀ ∉ posT := fun h => hstar A₀ (mem_filter.mp h).1 (mem_filter.mp h).2 h0A0
        have hA0_L0 : A₀ ∈ L0 := mem_filter.mpr ⟨(mem_union.mp (hPsub hA0P)).resolve_right hA0_notT, h0A0⟩
        refine ⟨(Q, A₀), mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hc2⟩, hA0_L0⟩, ?_⟩
        apply Finset.Subset.antisymm
        · intro S hS; rcases mem_insert.mp hS with rfl | hSQ; exact hA0P; exact (mem_inter.mp hSQ).1
        · intro S hSP; by_contra hSnot; rw [mem_insert, not_or] at hSnot
          have hSne1 : S ≠ T₁ := fun h => by subst h; exact hSnot.2 (show S ∈ P ∩ posT from hQeq.symm ▸ mem_insert_self S _)
          have hSne2 : S ≠ T₂ := fun h => by subst h; exact hSnot.2 (show S ∈ P ∩ posT from hQeq.symm ▸ mem_insert_of_mem (mem_singleton_self S))
          obtain ⟨v, _, hvS, hvuniq⟩ := hPpriv S hSP
          by_cases hv0 : v = 0; · exact hvuniq A₀ hA0P (Ne.symm hSnot.1) (hv0 ▸ h0A0)
          by_cases hvk1 : v = k₁; · exact hvuniq T₂ hT2P hSne2.symm (by rw [hT2eq]; simp [hvk1, hk1, hk12])
          exact hvuniq T₁ hT1P hSne1.symm (by rw [hT1eq]; simp [hv0, hvk1])
      · rintro ⟨Q, A₀⟩ hp; obtain ⟨hQ, hA0⟩ := mem_product.mp hp
        have hA0notQ : A₀ ∉ Q := fun h => Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp hA0).1 ((mem_powersetCard.mp hQ).1 h)
        rw [Finset.prod_insert hA0notQ, mul_comm]
    rw [hbij2, Finset.sum_product]
    simp_rw [← Finset.mul_sum, hL0_sum, mul_one]
  -- Combine algebraically: Tsum - e2 ≥ Tsum - (3/8) Tsum^2
  rw [hM0, hM1, hM2]
  let Tsum := ∑ T ∈ posT, x T
  let e2 := ∑ Q ∈ posT.powersetCard 2, ∏ T ∈ Q, x T
  have hsum_er : ∑ T ∈ posT, x T * ∑ T' ∈ posT.erase T, x T' = 2 * e2 := by
    have h1 : ∑ T ∈ posT, x T * ∑ T' ∈ posT.erase T, x T' =
        ∑ p ∈ posT.offDiag, x p.1 * x p.2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma' posT (fun T => posT.erase T)]
      refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp; obtain ⟨ha, hb⟩ := mem_sigma.mp hp; obtain ⟨hba, hb'⟩ := mem_erase.mp hb
        exact mem_offDiag.mpr ⟨ha, hb', hba.symm⟩
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; cases h; rfl
      · rintro ⟨a, b⟩ hp; obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
        exact ⟨⟨a, b⟩, mem_sigma.mpr ⟨ha, mem_erase.mpr ⟨hab.symm, hb⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [h1]
    have hmaps : ∀ p ∈ posT.offDiag, ({p.1, p.2} : Finset (Finset (Fin 5))) ∈ posT.powersetCard 2 := by
      rintro ⟨a, b⟩ hp; obtain ⟨ha, hb, hne⟩ := mem_offDiag.mp hp
      exact mem_powersetCard.mpr ⟨fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, Finset.card_pair hne⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ Q ∈ posT.powersetCard 2,
        ∑ p ∈ posT.offDiag.filter (fun p => ({p.1, p.2} : Finset (Finset (Fin 5))) = Q), x p.1 * x p.2 =
        2 * ∏ T ∈ Q, x T := by
      intro Q hQ; obtain ⟨hQsub, hQc2⟩ := mem_powersetCard.mp hQ
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hQc2
      have hfilt : posT.offDiag.filter (fun p => ({p.1, p.2} : Finset (Finset (Fin 5))) = {a, b}) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩; simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]; constructor
        · rintro ⟨⟨_, _, huv⟩, hpair⟩
          have hu : u ∈ ({a, b} : Finset (Finset (Fin 5))) := hpair ▸ by simp
          have hv : v ∈ ({a, b} : Finset (Finset (Fin 5))) := hpair ▸ by simp
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (huv rfl).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hQsub (by simp), hQsub (by simp), hab⟩, rfl⟩
          · exact ⟨⟨hQsub (by simp), hQsub (by simp), hab.symm⟩, Finset.pair_comm _ _⟩
      rw [hfilt, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1), Finset.prod_pair hab]; ring
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  have hM1_simp : ∑ T ∈ posT, x T * (1 - ∑ T' ∈ posT.erase T, x T') = Tsum - 2 * e2 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_er]; rfl
  have hCS : Tsum ^ 2 ≤ 4 * ∑ T ∈ posT, (x T) ^ 2 := by
    let S2 := ∑ T ∈ posT, (x T) ^ 2
    have hnn : 0 ≤ ∑ a ∈ posT, ∑ b ∈ posT, (x a - x b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ posT, ∑ b ∈ posT, (x a - x b) ^ 2 =
        2 * (posT.card : ℝ) * S2 - 2 * Tsum ^ 2 := by
      have h1 : ∀ a ∈ posT, ∑ b ∈ posT, (x a - x b) ^ 2 =
          (posT.card : ℝ) * (x a) ^ 2 - 2 * x a * Tsum + S2 := fun a _ => by
        have ht : ∀ b, (x a - x b) ^ 2 = (x a) ^ 2 - 2 * x a * x b + (x b) ^ 2 := fun b => by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      change (posT.card : ℝ) * S2 - 2 * Tsum * Tsum + (posT.card : ℝ) * S2 = _; ring
    have hc4 : (posT.card : ℝ) ≤ 4 := by exact_mod_cast hposT_card
    have hsum_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change Tsum ^ 2 ≤ 4 * S2; nlinarith only [hnn, hexp, hc4, hsum_nn]
  have hTsq : Tsum ^ 2 = (∑ T ∈ posT, (x T) ^ 2) + 2 * e2 := by
    rw [sq, Finset.sum_mul]
    have h1 : ∀ T ∈ posT, x T * ∑ T' ∈ posT, x T' = (x T) ^ 2 + x T * ∑ T' ∈ posT.erase T, x T' := fun T hT => by
      rw [← Finset.add_sum_erase posT x hT, mul_add, sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hsum_er]
  have he2_le : e2 ≤ (3 / 8 : ℝ) * Tsum ^ 2 := by linarith
  have hTsum_eq : Tsum = (∑ i : Fin 5, coordVec5 x i.val) / 3 := by
    rw [sum_coordVec5_triples]
    have heq : ∑ T ∈ posT, x T = ∑ T ∈ triples5S, x T :=
      Finset.sum_subset (Finset.filter_subset _ _) fun T hT hnot =>
        le_antisymm (not_lt.mp fun hp => hnot (mem_filter.mpr ⟨hT, hp⟩)) (hx.1 T (mem_filter.mp hT).1)
    dsimp only [Tsum]; rw [heq]; ring
  have hF : (52742254384411 / 120000000000000 : ℝ) ≤ FUnivReal (coordVec5 x) := F_univ_ge_residual (coordVec5_TypeSValid hx)
  unfold FUnivReal at hF
  rw [← hTsum_eq] at hF
  rw [hM1_simp]; change _ ≤ PsiEmptyReal (coordVec5 x) + (Tsum - 2 * e2) + e2
  linarith

set_option maxHeartbeats 2500000 in
/-- **Lemma S1 — Case 2 (`K_3` Triangle Face):**
    If the positive triples of `x ∈ InPr 5` are `{0,3,4}, {1,3,4}, {2,3,4}`, then
    `Psi (suppS 5) univ x ≥ FUnivReal (coordVec5 x) ≥ 2/5`. -/
private lemma Psi_suppS5_K3_ge {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x)
    (hK3 : triples5S.filter (fun T => 0 < x T) = ({{0, 3, 4}, {1, 3, 4}, {2, 3, 4}} : Finset (Finset (Fin 5)))) :
    (52742254384411 / 120000000000000 : ℝ) ≤ Psi (suppS 5) Finset.univ x := by
  let Tfn : Fin 3 → Finset (Fin 5) := fun i => {⟨i.val, by omega⟩, 3, 4}
  have hTfn_inj : Function.Injective Tfn := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  let posT : Finset (Finset (Fin 5)) := triples5S.filter (fun T => 0 < x T)
  have hposT_img : posT = Finset.univ.image Tfn := by
    rw [show posT = {{0, 3, 4}, {1, 3, 4}, {2, 3, 4}} from hK3]
    ext S; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [Tfn]
  let compE : Finset (Finset (Fin 5)) := {{0, 1}, {0, 2}, {1, 2}}
  have hcomp_zero : ∀ e ∈ compE, x e = 0 := by
    intro e he; simp only [compE, mem_insert, mem_singleton] at he
    have hpos_i : ∀ i : Fin 3, Tfn i ∈ triples5S ∧ 0 < x (Tfn i) := fun i =>
      mem_filter.mp (hposT_img.symm ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)
    rcases he with rfl | rfl | rfl
    · have h2 := (InPr5_triple_props hx).1 (Tfn 2) (hpos_i 2).1 (hpos_i 2).2
      rwa [show Finset.univ \ Tfn 2 = ({0, 1} : Finset (Fin 5)) by decide] at h2
    · have h1 := (InPr5_triple_props hx).1 (Tfn 1) (hpos_i 1).1 (hpos_i 1).2
      rwa [show Finset.univ \ Tfn 1 = ({0, 2} : Finset (Fin 5)) by decide] at h1
    · have h0 := (InPr5_triple_props hx).1 (Tfn 0) (hpos_i 0).1 (hpos_i 0).2
      rwa [show Finset.univ \ Tfn 0 = ({1, 2} : Finset (Fin 5)) by decide] at h0
  let S_le : Finset (Finset (Fin 5)) := suppS5_le2 \ compE
  let S' : Finset (Finset (Fin 5)) := S_le ∪ posT
  have hS'_sub : S' ⊆ suppS 5 := fun A hA => by
    rcases mem_union.mp hA with h1 | h2
    · exact (mem_filter.mp (mem_sdiff.mp h1).1).1
    · exact (mem_filter.mp (mem_filter.mp h2).1).1
  have hS'_zero : ∀ A ∈ suppS 5, A ∉ S' → x A = 0 := fun A hA hAnot => by
    by_cases hle2 : A.card ≤ 2
    · have hAc : A ∈ compE := by
        by_contra hc; exact hAnot (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hA, hle2⟩, hc⟩))
      exact hcomp_zero A hAc
    · have hc3 : A.card = 3 := by have := (mem_filter.mp hA).2; omega
      have hnotpos : ¬ 0 < x A := fun hp => hAnot (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hA, hc3⟩, hp⟩))
      exact le_antisymm (not_lt.mp hnotpos) (hx.1 A hA)
  rw [Psi_eq_of_zero hS'_sub hS'_zero]
  have hdisj_Sle_posT : Disjoint S_le posT := Finset.disjoint_left.mpr fun A h1 h2 => by
    have c1 := (mem_filter.mp (mem_sdiff.mp h1).1).2
    have c2 := (mem_filter.mp (mem_filter.mp h2).1).2; omega
  let Ai : Fin 3 → Finset (Finset (Fin 5)) := fun i => S_le.filter (fun A => (⟨i.val, by omega⟩ : Fin 5) ∈ A)
  have hAi_excl : ∀ (i j : Fin 3), i ≠ j → ∀ A ∈ Ai i, (⟨j.val, by omega⟩ : Fin 5) ∉ A := by
    intro i j hij A hA
    have hA_Sle := (mem_filter.mp hA).1; have hiA := (mem_filter.mp hA).2
    intro hjA
    have hAle2 := mem_sdiff.mp hA_Sle
    have hne : (⟨i.val, by omega⟩ : Fin 5) ≠ ⟨j.val, by omega⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
    have hAeq : A = {⟨i.val, by omega⟩, ⟨j.val, by omega⟩} := (Finset.eq_of_subset_of_card_le
      (fun v hv => by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hne]; exact (mem_filter.mp hAle2.1).2)).symm
    have hin : ({⟨i.val, by omega⟩, ⟨j.val, by omega⟩} : Finset (Fin 5)) ∈ compE := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    exact hAle2.2 (hAeq ▸ hin)
  have hAi_sum : ∀ i : Fin 3, ∑ A ∈ Ai i, x A = 1 - x (Tfn i) := by
    intro i
    let vi : Fin 5 := ⟨i.val, by omega⟩
    let F := (suppS 5).filter (fun S => vi ∈ S)
    have hTnot : Tfn i ∉ Ai i := fun h => Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp h).1
      (hposT_img.symm ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)
    have hsub : insert (Tfn i) (Ai i) ⊆ F := fun A hA => by
      rcases mem_insert.mp hA with rfl | hAi
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (hposT_img.symm ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)).1).1, by simp [Tfn, vi]⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hAi).1).1).1, (mem_filter.mp hAi).2⟩
    have hsum : ∑ A ∈ insert (Tfn i) (Ai i), x A = ∑ A ∈ F, x A := by
      refine Finset.sum_subset hsub fun A hA hAnot => ?_
      obtain ⟨hA5, hviA⟩ := mem_filter.mp hA
      by_cases hle2 : A.card ≤ 2
      · have hAc : A ∈ compE := by
          by_contra hc; exact hAnot (mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hA5, hle2⟩, hc⟩, hviA⟩))
        exact hcomp_zero A hAc
      · have hc3 : A.card = 3 := by have := (mem_filter.mp hA5).2; omega
        have hnotpos : ¬ 0 < x A := fun hp => by
          have hAt : A ∈ posT := mem_filter.mpr ⟨mem_filter.mpr ⟨hA5, hc3⟩, hp⟩
          rw [hposT_img] at hAt; obtain ⟨j, _, rfl⟩ := mem_image.mp hAt
          have hij : j = i := by
            fin_cases i <;> fin_cases j <;> simp [Tfn, vi] at hviA <;> rfl
          subst hij; exact hAnot (mem_insert_self _ _)
        exact le_antisymm (not_lt.mp hnotpos) (hx.1 A hA5)
    rw [Finset.sum_insert hTnot] at hsum
    have hF1 : ∑ A ∈ F, x A = 1 := hx.2.1 vi
    linarith
  -- Partition minimalCovers S' univ into M0 (0 triples) and Mpos (≥ 1 triple)
  let MC := minimalCovers S' Finset.univ
  let M0 := MC.filter (fun P => P ∩ posT = ∅)
  let Mpos := MC.filter (fun P => (P ∩ posT).Nonempty)
  have hpart : MC = M0 ∪ Mpos := by
    ext P; simp only [M0, Mpos, mem_union, mem_filter]
    by_cases h : P ∩ posT = ∅ <;> simp [h, Finset.nonempty_iff_ne_empty]
  have hdisj0p : Disjoint M0 Mpos := Finset.disjoint_left.mpr fun P h1 h2 =>
    (mem_filter.mp h2).2.ne_empty (mem_filter.mp h1).2
  unfold Psi; change _ ≤ ∑ P ∈ MC, ∏ A ∈ P, x A
  rw [hpart, Finset.sum_union hdisj0p]
  have hM0 : ∑ P ∈ M0, ∏ A ∈ P, x A = PsiEmptyReal (coordVec5 x) := by
    have hM0_eq : M0 = minimalCovers S_le Finset.univ := by
      ext P; simp only [M0, MC, mem_filter, isMinimalCover_iff_private,
        Finset.eq_empty_iff_forall_notMem, mem_inter]
      constructor
      · rintro ⟨⟨hsub, hcov, hpriv⟩, hno⟩
        refine ⟨fun A hA => (mem_union.mp (hsub hA)).resolve_right fun h => hno A ⟨hA, h⟩, hcov, hpriv⟩
      · rintro ⟨hsub, hcov, hpriv⟩
        refine ⟨⟨fun A hA => mem_union_left _ (hsub hA), hcov, hpriv⟩,
          fun A ⟨hAP, hAt⟩ => Finset.disjoint_left.mp hdisj_Sle_posT (hsub hAP) hAt⟩
    rw [hM0_eq]; change Psi S_le Finset.univ x = PsiEmptyReal (coordVec5 x)
    rw [← Psi_eq_of_zero (S := suppS5_le2) (S' := S_le) Finset.sdiff_subset
      (fun A hA hAnot => hcomp_zero A (by by_contra hc; exact hAnot (mem_sdiff.mpr ⟨hA, hc⟩)))]
    exact Psi_le2_eq_PsiEmptyReal hx
  -- Unified bijection on Mpos indexed by nonempty I ⊆ Fin 3 and f ∈ ∏_{j ∈ univ \ I} Ai j
  have hMpos : ∑ P ∈ Mpos, ∏ A ∈ P, x A =
      1 - ∏ i : Fin 3, (1 - x (Tfn i)) := by
    let NonempI := (Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty
    have hfib : ∑ P ∈ Mpos, ∏ A ∈ P, x A =
        ∑ I ∈ NonempI, ∑ P ∈ Mpos.filter (fun P => P ∩ posT = I.image Tfn), ∏ A ∈ P, x A := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext P; simp only [NonempI, mem_biUnion, mem_filter, mem_powerset, subset_univ, true_and]
        constructor
        · intro hP
          let I := (Finset.univ : Finset (Fin 3)).filter (fun i => Tfn i ∈ P)
          have hIeq : P ∩ posT = I.image Tfn := by
            ext S; simp only [I, hposT_img, mem_inter, mem_image, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨hSP, i, hEq⟩ => ⟨i, hEq ▸ hSP, hEq⟩, fun ⟨i, hiP, hEq⟩ => ⟨hEq ▸ hiP, i, hEq⟩⟩
          have hIne : I.Nonempty := by
            obtain ⟨S, hS⟩ := (mem_filter.mp hP).2; rw [hIeq] at hS
            obtain ⟨i, hi, _⟩ := mem_image.mp hS; exact ⟨i, hi⟩
          exact ⟨I, hIne, hP, hIeq⟩
        · rintro ⟨_, _, hP, _⟩; exact hP
      · intro I₁ _ I₂ _ hne; exact Finset.disjoint_left.mpr fun P h1 h2 => by
          have heq : I₁.image Tfn = I₂.image Tfn := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
          exact hne (Finset.image_injective hTfn_inj heq)
    rw [hfib]
    have hI_term : ∀ I ∈ NonempI,
        ∑ P ∈ Mpos.filter (fun P => P ∩ posT = I.image Tfn), ∏ A ∈ P, x A =
        (∏ i ∈ I, x (Tfn i)) * ∏ j ∈ Finset.univ \ I, (1 - x (Tfn j)) := by
      intro I hI; have hIne : I.Nonempty := (mem_filter.mp hI).2
      let Choice := Fintype.piFinset (fun j : ↑(Finset.univ \ I) => Ai j.1)
      have hbij : ∑ P ∈ Mpos.filter (fun P => P ∩ posT = I.image Tfn), ∏ A ∈ P, x A =
          ∑ f ∈ Choice, (∏ i ∈ I, x (Tfn i)) * ∏ j : ↑(Finset.univ \ I), x (f j) := by
        symm
        refine Finset.sum_bij (fun f _ => I.image Tfn ∪ Finset.univ.image f) ?_ ?_ ?_ ?_
        · intro f hf
          have hfAi : ∀ j : ↑(Finset.univ \ I), f j ∈ Ai j.1 := fun j => Fintype.mem_piFinset.mp hf j
          have hinter : (I.image Tfn ∪ Finset.univ.image f) ∩ posT = I.image Tfn := by
            ext S; simp only [mem_inter, mem_union, mem_image, mem_univ, true_and]; constructor
            · rintro ⟨(⟨i, hi, rfl⟩ | ⟨j, rfl⟩), hSpos⟩
              · exact ⟨i, hi, rfl⟩
              · exact (Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp (hfAi j)).1 hSpos).elim
            · rintro ⟨i, hi, rfl⟩; exact ⟨Or.inl ⟨i, hi, rfl⟩, hposT_img.symm ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨isMinimalCover_iff_private.mpr ⟨?_, ?_, ?_⟩,
            by rw [hinter]; exact hIne.image Tfn⟩, hinter⟩
          · intro S hS; rcases mem_union.mp hS with h1 | h2
            · obtain ⟨i, _, rfl⟩ := mem_image.mp h1
              exact mem_union_right _ (hposT_img.symm ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)
            · obtain ⟨j, _, rfl⟩ := mem_image.mp h2
              exact mem_union_left _ (mem_filter.mp (hfAi j)).1
          · intro v _
            by_cases hv3 : v.val < 3
            · let j : Fin 3 := ⟨v.val, hv3⟩
              have hvj : v = ⟨j.val, by omega⟩ := Fin.ext rfl
              by_cases hjI : j ∈ I
              · exact ⟨Tfn j, mem_union_left _ (mem_image.mpr ⟨j, hjI, rfl⟩), by rw [hvj]; simp [Tfn]⟩
              · exact ⟨f ⟨j, mem_sdiff.mpr ⟨mem_univ j, hjI⟩⟩,
                  mem_union_right _ (mem_image.mpr ⟨⟨j, mem_sdiff.mpr ⟨mem_univ j, hjI⟩⟩, mem_univ _, rfl⟩),
                  hvj ▸ (mem_filter.mp (hfAi ⟨j, mem_sdiff.mpr ⟨mem_univ j, hjI⟩⟩)).2⟩
            · obtain ⟨i₀, hi₀⟩ := hIne
              refine ⟨Tfn i₀, mem_union_left _ (mem_image.mpr ⟨i₀, hi₀, rfl⟩), ?_⟩
              have hv34 : v = 3 ∨ v = 4 := by fin_cases v <;> simp at hv3 ⊢
              rcases hv34 with rfl | rfl <;> simp [Tfn]
          · intro S hS; rcases mem_union.mp hS with h1 | h2
            · obtain ⟨i, hiI, rfl⟩ := mem_image.mp h1
              refine ⟨⟨i.val, by omega⟩, mem_univ _, by simp [Tfn], fun B hB hne => ?_⟩
              rcases mem_union.mp hB with hB1 | hB2
              · obtain ⟨j, _, rfl⟩ := mem_image.mp hB1
                have hij : i ≠ j := fun h => hne (by rw [h])
                fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
              · obtain ⟨j, _, rfl⟩ := mem_image.mp hB2
                have hij : j.1 ≠ i := fun h => (mem_sdiff.mp j.2).2 (h ▸ hiI)
                exact hAi_excl j.1 i hij (f j) (hfAi j)
            · obtain ⟨j, _, rfl⟩ := mem_image.mp h2
              refine ⟨⟨j.1.val, by omega⟩, mem_univ _, (mem_filter.mp (hfAi j)).2, fun B hB hne => ?_⟩
              rcases mem_union.mp hB with hB1 | hB2
              · obtain ⟨i, hiI, rfl⟩ := mem_image.mp hB1
                have hij : j.1 ≠ i := fun h => (mem_sdiff.mp j.2).2 (h ▸ hiI)
                rcases j with ⟨jv, _⟩; dsimp only at hij ⊢
                fin_cases i <;> fin_cases jv <;> first | exact (hij rfl).elim | simp [Tfn]
              · obtain ⟨j', _, rfl⟩ := mem_image.mp hB2
                have hjj : j'.1 ≠ j.1 := fun h => hne (congrArg f (Subtype.ext h))
                exact hAi_excl j'.1 j.1 hjj (f j') (hfAi j')
        · intro f₁ hf₁ f₂ hf₂ heq; funext j
          have hm : f₁ j ∈ I.image Tfn ∪ Finset.univ.image f₂ :=
            heq ▸ mem_union_right _ (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
          rcases mem_union.mp hm with h1 | h2
          · obtain ⟨i, _, hEq⟩ := mem_image.mp h1
            exact (Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp (Fintype.mem_piFinset.mp hf₁ j)).1
              (hEq ▸ hposT_img.symm ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)).elim
          · obtain ⟨j', _, hEq⟩ := mem_image.mp h2
            by_cases hjj : j' = j; · rw [← hEq, hjj]
            · exfalso
              have hne : j'.1 ≠ j.1 := fun h => hjj (Subtype.ext h)
              exact hAi_excl j'.1 j.1 hne (f₂ j') (Fintype.mem_piFinset.mp hf₂ j')
                (hEq ▸ (mem_filter.mp (Fintype.mem_piFinset.mp hf₁ j)).2)
        · intro P hP
          obtain ⟨hPmpos, hinter⟩ := mem_filter.mp hP
          obtain ⟨hPsub, hPcov, hPpriv⟩ := isMinimalCover_iff_private.mp (mem_filter.mp hPmpos).1
          have hex : ∀ j : ↑(Finset.univ \ I), ∃ S ∈ P, S ∈ Ai j.1 := by
            intro j
            obtain ⟨S, hSP, hjS⟩ := hPcov ⟨j.1.val, by omega⟩ (mem_univ _)
            have hSnotT : S ∉ posT := fun hSt => by
              have hm : S ∈ I.image Tfn := hinter ▸ mem_inter.mpr ⟨hSP, hSt⟩
              obtain ⟨i, hiI, rfl⟩ := mem_image.mp hm
              have hij : j.1 ≠ i := fun h => (mem_sdiff.mp j.2).2 (h ▸ hiI)
              have : j.1 = i := by
                fin_cases i; all_goals (rcases j with ⟨jv, _⟩; fin_cases jv <;> simp [Tfn] at hjS ⊢)
              exact hij this
            exact ⟨S, hSP, mem_filter.mpr ⟨(mem_union.mp (hPsub hSP)).resolve_right hSnotT, hjS⟩⟩
          choose f hfP hfAi using hex
          refine ⟨f, Fintype.mem_piFinset.mpr hfAi, ?_⟩
          apply Finset.Subset.antisymm
          · intro S hS; rcases mem_union.mp hS with h1 | h2
            · exact (mem_inter.mp (hinter.symm ▸ h1)).1
            · obtain ⟨j, _, rfl⟩ := mem_image.mp h2; exact hfP j
          · intro S hSP; by_contra hSnot; rw [mem_union, not_or] at hSnot
            obtain ⟨v, _, hvS, hvuniq⟩ := hPpriv S hSP
            by_cases hv3 : v.val < 3
            · let j : Fin 3 := ⟨v.val, hv3⟩
              have hvj : v = ⟨j.val, by omega⟩ := Fin.ext rfl
              by_cases hjI : j ∈ I
              · exact hvuniq (Tfn j) (mem_inter.mp (hinter.symm ▸ mem_image.mpr ⟨j, hjI, rfl⟩)).1
                  (fun h => hSnot.1 (h ▸ mem_image.mpr ⟨j, hjI, rfl⟩)) (by rw [hvj]; simp [Tfn])
              · let j' : ↑(Finset.univ \ I) := ⟨j, mem_sdiff.mpr ⟨mem_univ j, hjI⟩⟩
                exact hvuniq (f j') (hfP j') (fun h => hSnot.2 (h ▸ mem_image.mpr ⟨j', mem_univ j', rfl⟩))
                  (hvj ▸ (mem_filter.mp (hfAi j')).2)
            · obtain ⟨i₀, hi₀⟩ := hIne
              have hv34 : v = 3 ∨ v = 4 := by fin_cases v <;> simp at hv3 ⊢
              exact hvuniq (Tfn i₀) (mem_inter.mp (hinter.symm ▸ mem_image.mpr ⟨i₀, hi₀, rfl⟩)).1
                (fun h => hSnot.1 (h ▸ mem_image.mpr ⟨i₀, hi₀, rfl⟩))
                (by rcases hv34 with rfl | rfl <;> simp [Tfn])
        · intro f hf
          have hfAi : ∀ j : ↑(Finset.univ \ I), f j ∈ Ai j.1 := fun j => Fintype.mem_piFinset.mp hf j
          have hdisj_u : Disjoint (I.image Tfn) (Finset.univ.image f) := Finset.disjoint_left.mpr fun S h1 h2 => by
            obtain ⟨i, _, rfl⟩ := mem_image.mp h1; obtain ⟨j, _, hEq⟩ := mem_image.mp h2
            exact Finset.disjoint_left.mp hdisj_Sle_posT (mem_filter.mp (hfAi j)).1
              (hEq ▸ hposT_img.symm ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩)
          have hfinj : Function.Injective f := fun j₁ j₂ heq => by
            by_contra hne
            have hne1 : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
            exact hAi_excl j₁.1 j₂.1 hne1 (f j₁) (hfAi j₁) (heq ▸ (mem_filter.mp (hfAi j₂)).2)
          rw [Finset.prod_union hdisj_u, Finset.prod_image (fun a _ b _ h => hTfn_inj h),
              Finset.prod_image (fun a _ b _ h => hfinj h)]
      rw [hbij, ← Finset.mul_sum, ← Finset.prod_univ_sum]
      apply congrArg ((∏ i ∈ I, x (Tfn i)) * ·)
      rw [← Finset.prod_coe_sort (Finset.univ \ I) (fun j => 1 - x (Tfn j))]
      exact Finset.prod_congr rfl fun j _ => hAi_sum j.1
    rw [Finset.sum_congr rfl hI_term]
    have hpow := Finset.prod_add (fun i : Fin 3 => x (Tfn i)) (fun i : Fin 3 => 1 - x (Tfn i)) Finset.univ
    have h1 : ∏ i : Fin 3, (x (Tfn i) + (1 - x (Tfn i))) = 1 := by simp
    have hsplit : (Finset.univ : Finset (Fin 3)).powerset = insert ∅ NonempI := by
      ext I; simp only [NonempI, mem_insert, mem_filter, mem_powerset, subset_univ, true_and]
      by_cases hI : I = ∅; · subst hI; simp
      · simp [hI, Finset.nonempty_iff_ne_empty.mpr hI]
    rw [h1, hsplit, Finset.sum_insert (by simp [NonempI])] at hpow
    simp only [Finset.prod_empty, Finset.sdiff_empty, one_mul] at hpow
    linarith
  rw [hM0, hMpos]
  let t0 := x (Tfn 0); let t1 := x (Tfn 1); let t2 := x (Tfn 2)
  have ht0 : 0 ≤ t0 := hx.1 (Tfn 0) (by decide)
  have ht1 : 0 ≤ t1 := hx.1 (Tfn 1) (by decide)
  have ht2 : 0 ≤ t2 := hx.1 (Tfn 2) (by decide)
  have hprod3 : ∏ i : Fin 3, (1 - x (Tfn i)) = (1 - t0) * (1 - t1) * (1 - t2) := by
    rw [Fin.prod_univ_three]
  have hTsum : (∑ i : Fin 5, coordVec5 x i.val) / 3 = t0 + t1 + t2 := by
    rw [sum_coordVec5_triples]
    have heq : ∑ T ∈ triples5S, x T = ∑ T ∈ posT, x T :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun T hT hnot =>
        le_antisymm (not_lt.mp fun hp => hnot (mem_filter.mpr ⟨hT, hp⟩)) (hx.1 T (mem_filter.mp hT).1)).symm
    rw [heq, hposT_img, Finset.sum_image (fun a _ b _ h => hTfn_inj h), Fin.sum_univ_three]; ring
  have hF : (52742254384411 / 120000000000000 : ℝ) ≤ FUnivReal (coordVec5 x) := F_univ_ge_residual (coordVec5_TypeSValid hx)
  unfold FUnivReal at hF
  rw [hTsum] at hF
  rw [hprod3]
  have hsq_nn : 0 ≤ (t0 - t1) ^ 2 + (t0 - t2) ^ 2 + (t1 - t2) ^ 2 := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have htprod : 0 ≤ t0 * t1 * t2 := mul_nonneg (mul_nonneg ht0 ht1) ht2
  have hTsq_nn : 0 ≤ (t0 + t1 + t2) ^ 2 := sq_nonneg _
  nlinarith only [hF, hsq_nn, htprod, hTsq_nn]

/-- **Universal Type `S` Lower Bound on `𝒫_5` (Exact Residual):**
    `52742254384411 / 120000000000000 ≤ Psi (suppS 5) univ x` for all `x ∈ InPr 5`. -/
theorem Psi_suppS5_ge_residual {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x) :
    (52742254384411 / 120000000000000 : ℝ) ≤ Psi (suppS 5) Finset.univ x := by
  let posT := triples5S.filter (fun T => 0 < x T)
  let E := posT.image (fun T => Finset.univ \ T)
  have hEsub : E ⊆ pairs5S := fun e he => by
    obtain ⟨T, hT, rfl⟩ := mem_image.mp he
    have hcard : (Finset.univ \ T).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, (mem_filter.mp (mem_filter.mp hT).1).2]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by omega⟩, hcard⟩
  have hEint : ∀ e₁ ∈ E, ∀ e₂ ∈ E, (e₁ ∩ e₂).Nonempty := fun e₁ h1 e₂ h2 => by
    obtain ⟨T₁, hT₁, rfl⟩ := mem_image.mp h1; obtain ⟨T₂, hT₂, rfl⟩ := mem_image.mp h2
    exact (InPr5_triple_props hx).2 T₁ (mem_filter.mp hT₁).1 T₂ (mem_filter.mp hT₂).1
      (mem_filter.mp hT₁).2 (mem_filter.mp hT₂).2
  rcases intersecting_pairs5_star_or_K3 hEsub hEint with ⟨c, hc⟩ | ⟨a, b, c, hab, hac, hbc, hEeq⟩
  · let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 c
    rw [← Psi_suppS5_perm σ x]
    refine Psi_suppS5_star_ge (InPr5_perm σ hx) fun T hT hpos => ?_
    have hTσ : T.image σ ∈ posT := mem_filter.mpr
      ⟨mem_filter.mpr ⟨(image_mem_suppS5 σ).mpr (mem_filter.mp hT).1,
        by rw [Finset.card_image_of_injective _ σ.injective]; exact (mem_filter.mp hT).2⟩, hpos⟩
    have hc_in : c ∈ Finset.univ \ T.image σ := hc _ (mem_image.mpr ⟨T.image σ, hTσ, rfl⟩)
    intro h0T
    exact (mem_sdiff.mp hc_in).2 (mem_image.mpr ⟨0, h0T, Equiv.swap_apply_left 0 c⟩)
  · have hrem : (Finset.univ \ ({a, b, c} : Finset (Fin 5))).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    obtain ⟨d, e, hde, hreq⟩ := Finset.card_eq_two.mp hrem
    have hnotd : d ∉ ({a, b, c} : Finset (Fin 5)) := (mem_sdiff.mp (hreq.symm ▸ mem_insert_self d _)).2
    have hnote : e ∉ ({a, b, c} : Finset (Fin 5)) := (mem_sdiff.mp (hreq.symm ▸ mem_insert_of_mem (mem_singleton_self e))).2
    simp only [mem_insert, mem_singleton, not_or] at hnotd hnote
    obtain ⟨τ, h0, h1, h2, h3, h4⟩ := exists_perm5_of_distinct hab hac (Ne.symm hnotd.1) (Ne.symm hnote.1)
      hbc (Ne.symm hnotd.2.1) (Ne.symm hnote.2.1) (Ne.symm hnotd.2.2) (Ne.symm hnote.2.2) hde
    rw [← Psi_suppS5_perm τ x]
    refine Psi_suppS5_K3_ge (InPr5_perm τ hx) ?_
    ext T; simp only [mem_filter, mem_insert, mem_singleton]
    have hcomp_iff : ∀ S : Finset (Fin 5), (Finset.univ \ S).image τ = Finset.univ \ S.image τ := fun S => by
      ext v; simp only [mem_image, mem_sdiff, mem_univ, true_and]
      exact ⟨fun ⟨u, hu, hEq⟩ ⟨w, hw, heq⟩ => hu ((τ.injective (heq.trans hEq.symm)) ▸ hw),
        fun hv => ⟨τ.symm v, fun h => hv ⟨τ.symm v, h, τ.apply_symm_apply v⟩, τ.apply_symm_apply v⟩⟩
    constructor
    · rintro ⟨hT3, hpos⟩
      have hTτ : T.image τ ∈ posT := mem_filter.mpr
        ⟨mem_filter.mpr ⟨(image_mem_suppS5 τ).mpr (mem_filter.mp hT3).1,
          by rw [Finset.card_image_of_injective _ τ.injective]; exact (mem_filter.mp hT3).2⟩, hpos⟩
      have hm : (Finset.univ \ T).image τ ∈ E := by rw [hcomp_iff]; exact mem_image.mpr ⟨T.image τ, hTτ, rfl⟩
      rw [hEeq] at hm; simp only [mem_insert, mem_singleton] at hm
      have hT_eq_of : ∀ (u v : Fin 5), (Finset.univ \ T).image τ = {τ u, τ v} → T = Finset.univ \ {u, v} := fun u v h => by
        have h1 : Finset.univ \ T = {u, v} := by
          ext z; have := congrArg (fun R => τ z ∈ R) h
          simpa [mem_image, mem_insert, mem_singleton, τ.injective.eq_iff] using this
        ext z; have := congrArg (fun R => z ∈ R) h1; simp only [mem_sdiff, mem_univ, true_and] at this ⊢; tauto
      rcases hm with h | h | h
      · right; right; rw [hT_eq_of 0 1 (by simpa [h0, h1] using h)]; decide
      · right; left; rw [hT_eq_of 0 2 (by simpa [h0, h2] using h)]; decide
      · left; rw [hT_eq_of 1 2 (by simpa [h1, h2] using h)]; decide
    · rintro (rfl | rfl | rfl)
      · have hm : ({b, c} : Finset (Fin 5)) ∈ E := hEeq ▸ by simp
        obtain ⟨T', hT', hT'c⟩ := mem_image.mp hm
        have hT'eq : ({0, 3, 4} : Finset (Fin 5)).image τ = T' := by
          have : (Finset.univ \ ({0, 3, 4} : Finset (Fin 5))).image τ = Finset.univ \ T' := by
            rw [show Finset.univ \ ({0, 3, 4} : Finset (Fin 5)) = {1, 2} by decide, hT'c,
                Finset.image_insert, Finset.image_singleton, h1, h2]
          rw [hcomp_iff] at this
          ext z; have := congrArg (fun R => z ∈ R) this; simp only [mem_sdiff, mem_univ, true_and] at this; tauto
        exact ⟨by decide, by change 0 < x (({0, 3, 4} : Finset (Fin 5)).image τ); rw [hT'eq]; exact (mem_filter.mp hT').2⟩
      · have hm : ({a, c} : Finset (Fin 5)) ∈ E := hEeq ▸ by simp
        obtain ⟨T', hT', hT'c⟩ := mem_image.mp hm
        have hT'eq : ({1, 3, 4} : Finset (Fin 5)).image τ = T' := by
          have : (Finset.univ \ ({1, 3, 4} : Finset (Fin 5))).image τ = Finset.univ \ T' := by
            rw [show Finset.univ \ ({1, 3, 4} : Finset (Fin 5)) = {0, 2} by decide, hT'c,
                Finset.image_insert, Finset.image_singleton, h0, h2]
          rw [hcomp_iff] at this
          ext z; have := congrArg (fun R => z ∈ R) this; simp only [mem_sdiff, mem_univ, true_and] at this; tauto
        exact ⟨by decide, by change 0 < x (({1, 3, 4} : Finset (Fin 5)).image τ); rw [hT'eq]; exact (mem_filter.mp hT').2⟩
      · have hm : ({a, b} : Finset (Fin 5)) ∈ E := hEeq ▸ by simp
        obtain ⟨T', hT', hT'c⟩ := mem_image.mp hm
        have hT'eq : ({2, 3, 4} : Finset (Fin 5)).image τ = T' := by
          have : (Finset.univ \ ({2, 3, 4} : Finset (Fin 5))).image τ = Finset.univ \ T' := by
            rw [show Finset.univ \ ({2, 3, 4} : Finset (Fin 5)) = {0, 1} by decide, hT'c,
                Finset.image_insert, Finset.image_singleton, h0, h1]
          rw [hcomp_iff] at this
          ext z; have := congrArg (fun R => z ∈ R) this; simp only [mem_sdiff, mem_univ, true_and] at this; tauto
        exact ⟨by decide, by change 0 < x (({2, 3, 4} : Finset (Fin 5)).image τ); rw [hT'eq]; exact (mem_filter.mp hT').2⟩

/-- **Headline Type `S` Universal Bound on `𝒫_5` (v1.0.0 compatibility):**
    `2 / 5 ≤ Psi (suppS 5) univ x` for all `x ∈ InPr 5`. -/
theorem Psi_suppS5_ge_two_fifths {x : Finset (Fin 5) → ℝ} (hx : InPr 5 x) :
    (2 / 5 : ℝ) ≤ Psi (suppS 5) Finset.univ x :=
  le_trans (by norm_num) (Psi_suppS5_ge_residual hx)

end TypeSLemmaS1

end BipartiteChoice
