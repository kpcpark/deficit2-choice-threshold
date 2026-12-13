import BipartiteChoice.TypeS

/-!
# BipartiteChoice — Module 4c: Type `S` Padding (`1 ≤ r ≤ 5`), Witness & Combinatorial Bridge (`BipartiteChoice/TypeSBridge.lean`)

Imports `BipartiteChoice.TypeS` (which proves `Psi_le2_eq_PsiEmptyReal` and
`Psi_suppS5_ge_residual`) and completes the Type `S` stack:
1. Padding reduction `1 ≤ r ≤ 5 → 𝒫_5` (`Psi_suppSr_ge_residual`).
2. Rational witness `witnessTypeS` in `𝒫_5` with exact value `290695477/626166288 < 1451/3125`.
3. Headline Proposition 4 (`mainTheoremCTypeS_proved : MainTheoremCTypeSStatement`).
4. Combinatorial Type `S` bridge `typeS_weight_ge_p_sq` for all `1 ≤ r ≤ 5`, `deficit A ≤ 2`.
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Padding `1 ≤ r ≤ 5 → 𝒫_5` (`Psi_suppSr_ge_residual`) -/

section TypeSPadding

/-- Pad a support weight function `x` on `Fin r` (`r ≤ 5`) to `Fin 5` by assigning unit weight
    to each isolated singleton `{j}` (`r ≤ j.val`) and zero to all mixed supports. -/
def pad5 {r : ℕ} (hr5 : r ≤ 5) (x : Finset (Fin r) → ℝ) (S : Finset (Fin 5)) : ℝ :=
  if ∀ v ∈ S, v.val < r then x (Finset.univ.filter fun i : Fin r => Fin.castLE hr5 i ∈ S)
  else if ∃ j : Fin 5, r ≤ j.val ∧ S = {j} then 1
  else 0

private lemma pre_map_castLE {r : ℕ} (hr5 : r ≤ 5) (T : Finset (Fin r)) :
    (Finset.univ.filter fun i : Fin r => Fin.castLE hr5 i ∈ T.map (Fin.castLEEmb hr5)) = T := by
  ext i; simp [Fin.castLEEmb]

private lemma map_pre_castLE {r : ℕ} (hr5 : r ≤ 5) {S : Finset (Fin 5)}
    (hS : ∀ v ∈ S, v.val < r) :
    (Finset.univ.filter fun i : Fin r => Fin.castLE hr5 i ∈ S).map (Fin.castLEEmb hr5) = S := by
  ext v; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hv; exact ⟨⟨v.val, hS v hv⟩, by simpa using hv, Fin.ext rfl⟩

private lemma pad5_map {r : ℕ} (hr5 : r ≤ 5) (x : Finset (Fin r) → ℝ) (T : Finset (Fin r)) :
    pad5 hr5 x (T.map (Fin.castLEEmb hr5)) = x T := by
  unfold pad5; simp [Fin.castLEEmb]

private lemma pad5_padSing {r : ℕ} (hr5 : r ≤ 5) (x : Finset (Fin r) → ℝ)
    {j : Fin 5} (hj : r ≤ j.val) :
    pad5 hr5 x {j} = 1 := by
  unfold pad5; simp [hj]

private lemma map_mem_suppS5_iff {r : ℕ} (hr5 : r ≤ 5) (T : Finset (Fin r)) :
    T.map (Fin.castLEEmb hr5) ∈ suppS 5 ↔ T ∈ suppS r := by
  simp [suppS]

private lemma pad5_InPr5 {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) {x : Finset (Fin r) → ℝ}
    (hx : InPr r x) :
    InPr 5 (pad5 hr5 x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS; unfold pad5
    split_ifs with h1 h2
    · have hpre : Finset.univ.filter (fun i : Fin r => Fin.castLE hr5 i ∈ S) ∈ suppS r := by
        rw [← map_mem_suppS5_iff hr5, map_pre_castLE hr5 h1]; exact hS
      exact hx.1 _ hpre
    · norm_num
    · norm_num
  · intro i
    by_cases hi : i.val < r
    · let i' : Fin r := ⟨i.val, hi⟩
      let E_i := ((suppS r).filter (fun T => i' ∈ T)).image (fun T => T.map (Fin.castLEEmb hr5))
      have hsub : E_i ⊆ (suppS 5).filter (fun S => i ∈ S) := fun S hS => by
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
        obtain ⟨hTr, hi'T⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨(map_mem_suppS5_iff hr5 T).mpr hTr,
          mem_map.mpr ⟨i', hi'T, Fin.ext rfl⟩⟩
      have hsum_eq : ∑ S ∈ E_i, pad5 hr5 x S = ∑ S ∈ (suppS 5).filter (fun S => i ∈ S), pad5 hr5 x S := by
        refine Finset.sum_subset hsub fun S hS hSnot => ?_
        obtain ⟨hS5, hiS⟩ := mem_filter.mp hS
        unfold pad5
        split_ifs with h1 h2
        · exfalso; apply hSnot
          let T := Finset.univ.filter (fun j : Fin r => Fin.castLE hr5 j ∈ S)
          have hTeq : T.map (Fin.castLEEmb hr5) = S := map_pre_castLE hr5 h1
          have hTr : T ∈ suppS r := (map_mem_suppS5_iff hr5 T).mp (hTeq.symm ▸ hS5)
          have hi'T : i' ∈ T := mem_filter.mpr ⟨mem_univ i', by simpa [i'] using hiS⟩
          exact mem_image.mpr ⟨T, mem_filter.mpr ⟨hTr, hi'T⟩, hTeq⟩
        · exfalso; obtain ⟨j, hj, rfl⟩ := h2
          have := mem_singleton.mp hiS; subst this; omega
        · rfl
      rw [← hsum_eq]
      have hinj : Function.Injective (fun T : Finset (Fin r) => T.map (Fin.castLEEmb hr5)) :=
        fun T₁ T₂ h => by simpa [pre_map_castLE] using congrArg (fun S => Finset.univ.filter (fun j : Fin r => Fin.castLE hr5 j ∈ S)) h
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      rw [Finset.sum_congr rfl fun T _ => pad5_map hr5 x T]
      exact hx.2.1 i'
    · have hir : r ≤ i.val := by omega
      have hmem : ({i} : Finset (Fin 5)) ∈ (suppS 5).filter (fun S => i ∈ S) := by simp [suppS]
      have hsum_eq : ∑ S ∈ ({{i}} : Finset (Finset (Fin 5))), pad5 hr5 x S =
          ∑ S ∈ (suppS 5).filter (fun S => i ∈ S), pad5 hr5 x S := by
        refine Finset.sum_subset (Finset.singleton_subset_iff.mpr hmem) fun S hS hSnot => ?_
        obtain ⟨_, hiS⟩ := mem_filter.mp hS
        have hSne : S ≠ {i} := fun h => hSnot (mem_singleton.mpr h)
        unfold pad5
        split_ifs with h1 h2
        · exfalso; have := h1 i hiS; omega
        · exfalso; obtain ⟨j, _, rfl⟩ := h2
          have := mem_singleton.mp hiS; subst this; exact hSne rfl
        · rfl
      rw [← hsum_eq, Finset.sum_singleton, pad5_padSing hr5 x hir]
  · intro P hP hcov
    let Hi := (Finset.univ : Finset (Fin 5)).filter (fun j => r ≤ j.val)
    let P_hi := P.filter (fun S => ∃ j : Fin 5, r ≤ j.val ∧ S = {j})
    let P_lo := P \ P_hi
    have hhi_sub : Hi.image (fun j => ({j} : Finset (Fin 5))) ⊆ P_hi := by
      intro S hS; obtain ⟨j, hj, rfl⟩ := mem_image.mp hS
      have hjr : r ≤ j.val := (mem_filter.mp hj).2
      obtain ⟨A, hAP, hjA⟩ := mem_biUnion.mp (hcov (mem_univ j))
      have hposA : 0 < pad5 hr5 x A := (hP A hAP).2
      have hnotlow : ¬ ∀ v ∈ A, v.val < r := fun h => by have := h j hjA; omega
      have hA_eq : A = {j} := by
        unfold pad5 at hposA; simp only [hnotlow, ↓reduceIte] at hposA
        split_ifs at hposA with h2
        · obtain ⟨j', _, rfl⟩ := h2; rw [mem_singleton.mp hjA]
        · linarith
      exact mem_filter.mpr ⟨hA_eq ▸ hAP, ⟨j, hjr, rfl⟩⟩
    have hHi_card : Hi.card = 5 - r := by
      have hcompl : Finset.univ \ Hi = Finset.univ.map (Fin.castLEEmb hr5) := by
        ext v; simp only [Hi, mem_sdiff, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        constructor
        · intro hv; exact ⟨⟨v.val, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; simp only [Fin.val_castLE]; have := i.isLt; omega
      have h1 : (Finset.univ \ Hi).card = r := by rw [hcompl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h1
      have hle : Hi.card ≤ 5 := le_trans (Finset.card_le_univ Hi) (by simp)
      omega
    have hPhi_ge : 5 - r ≤ P_hi.card := by
      calc 5 - r = Hi.card := hHi_card.symm
        _ = (Hi.image (fun j => ({j} : Finset (Fin 5)))).card := (Finset.card_image_of_injective _ Finset.singleton_injective).symm
        _ ≤ P_hi.card := Finset.card_le_card hhi_sub
    let pre : Finset (Fin 5) → Finset (Fin r) := fun S => Finset.univ.filter (fun i : Fin r => Fin.castLE hr5 i ∈ S)
    have hPlo_prop : ∀ S ∈ P_lo, (∀ v ∈ S, v.val < r) ∧ pre S ∈ suppS r ∧ 0 < x (pre S) := by
      intro S hS
      have hSP := (mem_sdiff.mp hS).1
      have hnot := (mem_sdiff.mp hS).2
      have hpos := (hP S hSP).2
      have hall : ∀ v ∈ S, v.val < r := by
        by_contra hbad
        unfold pad5 at hpos; simp only [hbad, ↓reduceIte] at hpos
        split_ifs at hpos with h2
        · exact hnot (mem_filter.mpr ⟨hSP, h2⟩)
        · linarith
      have hpre_eq : (pre S).map (Fin.castLEEmb hr5) = S := map_pre_castLE hr5 hall
      have hpre_supp : pre S ∈ suppS r := (map_mem_suppS5_iff hr5 (pre S)).mp (hpre_eq.symm ▸ (hP S hSP).1)
      have hpre_pos : 0 < x (pre S) := by rw [← hpre_eq, pad5_map hr5 x (pre S)] at hpos; exact hpos
      exact ⟨hall, hpre_supp, hpre_pos⟩
    have hcov_r : Covers (P_lo.image pre) Finset.univ := by
      intro i _
      obtain ⟨S, hSP, hiS⟩ := mem_biUnion.mp (hcov (mem_univ (Fin.castLE hr5 i)))
      have hSlo : S ∈ P_lo := by
        refine mem_sdiff.mpr ⟨hSP, fun hhi => ?_⟩
        obtain ⟨_, j, hjr, rfl⟩ := mem_filter.mp hhi
        have heq := congrArg Fin.val (mem_singleton.mp hiS)
        simp only [Fin.val_castLE] at heq; have := i.isLt; omega
      exact mem_biUnion.mpr ⟨pre S, mem_image.mpr ⟨S, hSlo, rfl⟩, mem_filter.mpr ⟨mem_univ i, hiS⟩⟩
    have hr2_le : r - 2 ≤ P_lo.card := by
      calc r - 2 ≤ (P_lo.image pre).card := hx.2.2 (P_lo.image pre) (fun T hT => by
            obtain ⟨S, hSlo, rfl⟩ := mem_image.mp hT; exact (hPlo_prop S hSlo).2) hcov_r
        _ ≤ P_lo.card := Finset.card_image_le
    have hPcard : P_hi.card + P_lo.card = P.card := by
      have hu : P_hi ∪ P_lo = P := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      have hd : Disjoint P_hi P_lo := Finset.disjoint_sdiff
      rw [← Finset.card_union_of_disjoint hd, hu]
    omega

private lemma Psi_pad5_eq {r : ℕ} (hr5 : r ≤ 5) (x : Finset (Fin r) → ℝ) :
    Psi (suppS 5) Finset.univ (pad5 hr5 x) = Psi (suppS r) Finset.univ x := by
  let emb := Fin.castLEEmb hr5
  let PadSing := ((Finset.univ : Finset (Fin 5)).filter fun j => r ≤ j.val).image (fun j => ({j} : Finset (Fin 5)))
  let ImgS := (suppS r).image (fun T => T.map emb)
  let S' := ImgS ∪ PadSing
  have hS'_sub : S' ⊆ suppS 5 := fun S hS => by
    rcases mem_union.mp hS with h1 | h2
    · obtain ⟨T, hT, rfl⟩ := mem_image.mp h1; exact (map_mem_suppS5_iff hr5 T).mpr hT
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h2; simp [suppS]
  have hS'_zero : ∀ S ∈ suppS 5, S ∉ S' → pad5 hr5 x S = 0 := fun S hS hSnot => by
    unfold pad5
    split_ifs with h1 h2
    · exfalso; apply hSnot; refine mem_union_left _ ?_
      let T := Finset.univ.filter (fun i : Fin r => Fin.castLE hr5 i ∈ S)
      have hTeq : T.map emb = S := map_pre_castLE hr5 h1
      exact mem_image.mpr ⟨T, (map_mem_suppS5_iff hr5 T).mp (hTeq.symm ▸ hS), hTeq⟩
    · exfalso; obtain ⟨j, hj, rfl⟩ := h2
      exact hSnot (mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩, rfl⟩))
    · rfl
  rw [Psi_eq_of_zero hS'_sub hS'_zero]
  unfold Psi
  have hinjM : Function.Injective (fun T : Finset (Fin r) => T.map emb) := fun T₁ T₂ h => by
    simpa [pre_map_castLE, emb] using congrArg (fun S => Finset.univ.filter (fun i : Fin r => Fin.castLE hr5 i ∈ S)) h
  have hdisj_IP : Disjoint ImgS PadSing := Finset.disjoint_left.mpr fun S h1 h2 => by
    obtain ⟨T, _, rfl⟩ := mem_image.mp h1; obtain ⟨j, hj, heq⟩ := mem_image.mp h2
    have hjm : j ∈ T.map emb := heq ▸ mem_singleton_self j
    obtain ⟨i, _, hi⟩ := mem_map.mp hjm
    have hval := congrArg Fin.val hi; simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE] at hval
    have := (mem_filter.mp hj).2; have := i.isLt; omega
  symm
  refine Finset.sum_bij (fun P _ => P.image (fun T => T.map emb) ∪ PadSing) ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hPsub, hPcov, hPpriv⟩ := isMinimalCover_iff_private.mp hP
    rw [isMinimalCover_iff_private]
    refine ⟨?_, ?_, ?_⟩
    · intro S hS; rcases mem_union.mp hS with h1 | h2
      · obtain ⟨T, hTP, rfl⟩ := mem_image.mp h1; exact mem_union_left _ (mem_image.mpr ⟨T, hPsub hTP, rfl⟩)
      · exact mem_union_right _ h2
    · intro v _
      by_cases hv : v.val < r
      · obtain ⟨T, hTP, hvT⟩ := hPcov ⟨v.val, hv⟩ (mem_univ _)
        exact ⟨T.map emb, mem_union_left _ (mem_image.mpr ⟨T, hTP, rfl⟩),
          mem_map.mpr ⟨⟨v.val, hv⟩, hvT, Fin.ext rfl⟩⟩
      · exact ⟨{v}, mem_union_right _ (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, by omega⟩, rfl⟩),
          mem_singleton_self v⟩
    · intro S hS; rcases mem_union.mp hS with h1 | h2
      · obtain ⟨T, hTP, rfl⟩ := mem_image.mp h1
        obtain ⟨i, _, hiT, hiuniq⟩ := hPpriv T hTP
        refine ⟨emb i, mem_univ _, mem_map.mpr ⟨i, hiT, rfl⟩, fun B hB hne hmem => ?_⟩
        rcases mem_union.mp hB with hB1 | hB2
        · obtain ⟨T', hT'P, rfl⟩ := mem_image.mp hB1
          obtain ⟨i', hi'T', heq⟩ := mem_map.mp hmem
          have hii : i' = i := emb.injective heq
          exact hiuniq T' hT'P (fun h => hne (by rw [h])) (hii ▸ hi'T')
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp hB2
          have hval := congrArg Fin.val (mem_singleton.mp hmem)
          simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE] at hval
          have := (mem_filter.mp hj).2; have := i.isLt; omega
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h2
        refine ⟨j, mem_univ j, mem_singleton_self j, fun B hB hne hmem => ?_⟩
        rcases mem_union.mp hB with hB1 | hB2
        · obtain ⟨T, _, rfl⟩ := mem_image.mp hB1
          obtain ⟨i, _, hi⟩ := mem_map.mp hmem
          have hval := congrArg Fin.val hi; simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE] at hval
          have := (mem_filter.mp hj).2; have := i.isLt; omega
        · obtain ⟨j', _, rfl⟩ := mem_image.mp hB2
          exact hne (by rw [mem_singleton.mp hmem])
  · intro P₁ hP₁ P₂ hP₂ heq
    have h1sub := (isMinimalCover_iff_private.mp hP₁).1
    have h2sub := (isMinimalCover_iff_private.mp hP₂).1
    ext T; constructor <;> intro hT
    · have hm : T.map emb ∈ P₂.image (fun T => T.map emb) ∪ PadSing :=
        heq ▸ mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩)
      have hnotP : T.map emb ∉ PadSing :=
        Finset.disjoint_left.mp hdisj_IP (mem_image.mpr ⟨T, h1sub hT, rfl⟩)
      obtain ⟨T', hT'2, hEq⟩ := mem_image.mp ((mem_union.mp hm).resolve_right hnotP)
      exact (hinjM hEq) ▸ hT'2
    · have hm : T.map emb ∈ P₁.image (fun T => T.map emb) ∪ PadSing :=
        heq.symm ▸ mem_union_left _ (mem_image.mpr ⟨T, hT, rfl⟩)
      have hnotP : T.map emb ∉ PadSing :=
        Finset.disjoint_left.mp hdisj_IP (mem_image.mpr ⟨T, h2sub hT, rfl⟩)
      obtain ⟨T', hT'1, hEq⟩ := mem_image.mp ((mem_union.mp hm).resolve_right hnotP)
      exact (hinjM hEq) ▸ hT'1
  · intro Q hQ
    obtain ⟨hQsub, hQcov, hQpriv⟩ := isMinimalCover_iff_private.mp hQ
    have hPad_sub : PadSing ⊆ Q := by
      intro S hS; obtain ⟨j, hj, rfl⟩ := mem_image.mp hS
      obtain ⟨A, hAQ, hjA⟩ := hQcov j (mem_univ j)
      rcases mem_union.mp (hQsub hAQ) with h1 | h2
      · obtain ⟨T, _, rfl⟩ := mem_image.mp h1
        obtain ⟨i, _, hi⟩ := mem_map.mp hjA
        have hval := congrArg Fin.val hi; simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE] at hval
        have := (mem_filter.mp hj).2; have := i.isLt; omega
      · obtain ⟨j', _, rfl⟩ := mem_image.mp h2
        exact (mem_singleton.mp hjA) ▸ hAQ
    let pre : Finset (Fin 5) → Finset (Fin r) := fun S => Finset.univ.filter (fun i : Fin r => Fin.castLE hr5 i ∈ S)
    let P := (Q \ PadSing).image pre
    have hQlo_img : ∀ S ∈ Q \ PadSing, (pre S).map emb = S ∧ pre S ∈ suppS r := fun S hS => by
      have hSQ := (mem_sdiff.mp hS).1; have hSnot := (mem_sdiff.mp hS).2
      obtain ⟨T, hTr, rfl⟩ := mem_image.mp ((mem_union.mp (hQsub hSQ)).resolve_right hSnot)
      have hpeq : pre (T.map emb) = T := pre_map_castLE hr5 T
      exact ⟨by rw [hpeq], hpeq.symm ▸ hTr⟩
    have hPimg : P.image (fun T => T.map emb) = Q \ PadSing := by
      ext S; simp only [P, mem_image]; constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; rw [(hQlo_img A hA).1]; exact hA
      · intro hS; exact ⟨pre S, ⟨S, hS, rfl⟩, (hQlo_img S hS).1⟩
    refine ⟨P, isMinimalCover_iff_private.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro T hT; obtain ⟨S, hS, rfl⟩ := mem_image.mp hT; exact (hQlo_img S hS).2
    · intro i _
      obtain ⟨A, hAQ, hiA⟩ := hQcov (emb i) (mem_univ _)
      have hAnot : A ∉ PadSing := fun h => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        have hval := congrArg Fin.val (mem_singleton.mp hiA)
        simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE] at hval
        have := (mem_filter.mp hj).2; have := i.isLt; omega
      exact ⟨pre A, mem_image.mpr ⟨A, mem_sdiff.mpr ⟨hAQ, hAnot⟩, rfl⟩, mem_filter.mpr ⟨mem_univ i, hiA⟩⟩
    · intro T hT; obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
      obtain ⟨v, _, hvS, hvuniq⟩ := hQpriv S (mem_sdiff.mp hS).1
      have hvr : v.val < r := by
        by_contra hge
        have hmv : ({v} : Finset (Fin 5)) ∈ PadSing := mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, by omega⟩, rfl⟩
        exact hvuniq {v} (hPad_sub hmv) (fun h => (mem_sdiff.mp hS).2 (h ▸ hmv)) (mem_singleton_self v)
      refine ⟨⟨v.val, hvr⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, by simpa using hvS⟩, fun T' hT' hne hmem => ?_⟩
      obtain ⟨S', hS', rfl⟩ := mem_image.mp hT'
      have hSne : S' ≠ S := fun h => hne (by rw [h])
      exact hvuniq S' (mem_sdiff.mp hS').1 hSne (by simpa using (mem_filter.mp hmem).2)
    · rw [hPimg, Finset.sdiff_union_of_subset hPad_sub]
  · intro P hP
    have hPsub := (isMinimalCover_iff_private.mp hP).1
    have hdisj : Disjoint (P.image (fun T => T.map emb)) PadSing :=
      Finset.disjoint_left.mpr fun S h1 h2 => by
        obtain ⟨T, hTP, rfl⟩ := mem_image.mp h1
        exact Finset.disjoint_left.mp hdisj_IP (mem_image.mpr ⟨T, hPsub hTP, rfl⟩) h2
    have hpad1 : ∏ S ∈ PadSing, pad5 hr5 x S = 1 :=
      Finset.prod_eq_one fun S hS => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hS; exact pad5_padSing hr5 x (mem_filter.mp hj).2
    rw [Finset.prod_union hdisj, hpad1, mul_one, Finset.prod_image (fun a _ b _ h => hinjM h)]
    exact Finset.prod_congr rfl fun T _ => (pad5_map hr5 x T).symm

/-- **Tightened Universal Type `S` Bound on All `1 ≤ r ≤ 5` (`𝒫_r`):**
    `52742254384411 / 120000000000000 ≤ Psi (suppS r) univ x` for all `1 ≤ r ≤ 5`, `x ∈ InPr r`. -/
theorem Psi_suppSr_ge_residual {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    {x : Finset (Fin r) → ℝ} (hx : InPr r x) :
    (52742254384411 / 120000000000000 : ℝ) ≤ Psi (suppS r) Finset.univ x := by
  rw [← Psi_pad5_eq hr5 x]
  exact Psi_suppS5_ge_residual (pad5_InPr5 hr1 hr5 hx)

/-- **Universal Type `S` Bound on All `1 ≤ r ≤ 5` (`𝒫_r`, v1.0.0 compatibility):**
    `2 / 5 ≤ Psi (suppS r) univ x` for every `1 ≤ r ≤ 5` and `x ∈ InPr r`. -/
theorem Psi_suppSr_ge_two_fifths {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    {x : Finset (Fin r) → ℝ} (hx : InPr r x) :
    (2 / 5 : ℝ) ≤ Psi (suppS r) Finset.univ x :=
  le_trans (by norm_num) (Psi_suppSr_ge_residual hr1 hr5 hx)

end TypeSPadding

/-! ### 2. Rational Witness `witnessTypeS`, `MainTheoremCTypeSStatement` & Combinatorial Bridge -/

section TypeSMainAndBridge

/-- Feasibility of `witnessTypeS` in `𝒫_5`. -/
theorem witnessTypeS_inPr5 : InPr 5 witnessTypeS := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _; unfold witnessTypeS; split_ifs <;> norm_num
  · intro i
    rw [sum_suppS5_split]
    have hsing : witnessTypeS {i} = (7 / 33 : ℝ) := by simp [witnessTypeS]
    have hpair : ∑ j ∈ Finset.univ.erase i, witnessTypeS {i, j} = 4 * (13 / 66 : ℝ) := by
      have hterm : ∀ j ∈ Finset.univ.erase i, witnessTypeS {i, j} = (13 / 66 : ℝ) := fun j hj => by
        have hji : j ≠ i := (mem_erase.mp hj).1
        unfold witnessTypeS; rw [Finset.card_pair hji.symm]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have htri : ∑ T ∈ triples5S.filter (fun T => i ∈ T), witnessTypeS T = 0 := by
      refine Finset.sum_eq_zero fun T hT => ?_
      have hc3 : T.card = 3 := (mem_filter.mp (mem_filter.mp hT).1).2
      unfold witnessTypeS; simp [hc3]
    rw [hsing, hpair, htri]; norm_num
  · intro P hP hcov
    have hle2 : ∀ S ∈ P, S.card ≤ 2 := fun S hS => by
      have hpos := (hP S hS).2
      unfold witnessTypeS at hpos
      split_ifs at hpos with h1 h2
      · omega
      · omega
      · linarith
    have h5 : 5 ≤ 2 * P.card := by
      calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
        _ ≤ (P.biUnion id).card := Finset.card_le_card hcov
        _ ≤ ∑ S ∈ P, S.card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ P, 2 := Finset.sum_le_sum hle2
        _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- Exact rational evaluation `Psi (suppS 5) univ witnessTypeS = 290695477 / 626166288`. -/
theorem witnessTypeS_psi :
    Psi (suppS 5) Finset.univ witnessTypeS = (290695477 / 626166288 : ℝ) := by
  have hsub : suppS5_le2 ⊆ suppS 5 := Finset.filter_subset _ _
  have hzero : ∀ A ∈ suppS 5, A ∉ suppS5_le2 → witnessTypeS A = 0 := fun A hA hAnot => by
    have hgt2 : ¬ A.card ≤ 2 := fun h => hAnot (mem_filter.mpr ⟨hA, h⟩)
    unfold witnessTypeS; split_ifs with h1 h2 <;> [omega; omega; rfl]
  rw [Psi_eq_of_zero hsub hzero, Psi_le2_eq_PsiEmptyReal witnessTypeS_inPr5]
  have hs : ∀ i : Fin 5, sVal (coordVec5 witnessTypeS) i = (7 / 33 : ℝ) := fun i => by
    rw [sVal_coordVec5 witnessTypeS_inPr5 i]; simp [witnessTypeS]
  have he : ∀ {i j : Fin 5}, i ≠ j → coordVec5 witnessTypeS (edgeVar i.val j.val) = (13 / 66 : ℝ) :=
    fun hij => by rw [coordVec5_edge witnessTypeS hij]; unfold witnessTypeS; rw [Finset.card_pair hij]; norm_num
  have h120 : (Finset.univ : Finset (Equiv.Perm (Fin 5))).card = 120 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  unfold PsiEmptyReal
  have hP1 : (∏ i : Fin 5, sVal (coordVec5 witnessTypeS) i) = (7 / 33 : ℝ) ^ 5 := by
    simp_rw [hs]; norm_num
  have hP2 : (∑ i : Fin 5, ((∏ j ∈ Finset.univ.erase i, (sVal (coordVec5 witnessTypeS) j + coordVec5 witnessTypeS (edgeVar i.val j.val))) -
      ∏ j ∈ Finset.univ.erase i, sVal (coordVec5 witnessTypeS) j)) =
      5 * (((7 / 33 : ℝ) + 13 / 66) ^ 4 - (7 / 33 : ℝ) ^ 4) := by
    have hterm : ∀ i : Fin 5,
        (∏ j ∈ Finset.univ.erase i, (sVal (coordVec5 witnessTypeS) j + coordVec5 witnessTypeS (edgeVar i.val j.val))) -
        (∏ j ∈ Finset.univ.erase i, sVal (coordVec5 witnessTypeS) j) =
        ((7 / 33 : ℝ) + 13 / 66) ^ 4 - (7 / 33 : ℝ) ^ 4 := fun i => by
      have hcard4 : (Finset.univ.erase i).card = 4 := by
        rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_congr rfl fun j hj => by rw [hs j, he (mem_erase.mp hj).1.symm],
          Finset.prod_congr rfl fun j _ => hs j,
          Finset.prod_const, Finset.prod_const, hcard4]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hP3 : ∑ σ : Equiv.Perm (Fin 5), coordVec5 witnessTypeS (edgeVar (σ 0).val (σ 1).val) *
      sVal (coordVec5 witnessTypeS) (σ 2) * sVal (coordVec5 witnessTypeS) (σ 3) * sVal (coordVec5 witnessTypeS) (σ 4) =
      120 * ((13 / 66 : ℝ) * (7 / 33) * (7 / 33) * (7 / 33)) := by
    rw [Finset.sum_congr rfl fun σ _ => by
      rw [he (σ.injective.ne (show (0 : Fin 5) ≠ 1 by decide)), hs (σ 2), hs (σ 3), hs (σ 4)],
      Finset.sum_const, h120, nsmul_eq_mul]; norm_num
  have hP4 : ∑ σ : Equiv.Perm (Fin 5), coordVec5 witnessTypeS (edgeVar (σ 0).val (σ 1).val) *
      coordVec5 witnessTypeS (edgeVar (σ 2).val (σ 3).val) * sVal (coordVec5 witnessTypeS) (σ 4) =
      120 * ((13 / 66 : ℝ) * (13 / 66) * (7 / 33)) := by
    rw [Finset.sum_congr rfl fun σ _ => by
      rw [he (σ.injective.ne (show (0 : Fin 5) ≠ 1 by decide)),
          he (σ.injective.ne (show (2 : Fin 5) ≠ 3 by decide)), hs (σ 4)],
      Finset.sum_const, h120, nsmul_eq_mul]; norm_num
  have hP5 : ∑ σ : Equiv.Perm (Fin 5), coordVec5 witnessTypeS (edgeVar (σ 0).val (σ 1).val) *
      coordVec5 witnessTypeS (edgeVar (σ 2).val (σ 3).val) * coordVec5 witnessTypeS (edgeVar (σ 2).val (σ 4).val) =
      120 * ((13 / 66 : ℝ) * (13 / 66) * (13 / 66)) := by
    rw [Finset.sum_congr rfl fun σ _ => by
      rw [he (σ.injective.ne (show (0 : Fin 5) ≠ 1 by decide)),
          he (σ.injective.ne (show (2 : Fin 5) ≠ 3 by decide)),
          he (σ.injective.ne (show (2 : Fin 5) ≠ 4 by decide))],
      Finset.sum_const, h120, nsmul_eq_mul]; norm_num
  rw [hP1, hP2, hP3, hP4, hP5]
  norm_num

/-- **Headline Proposition 4 (`MainTheoremCTypeSStatement`) proved verbatim.** -/
theorem mainTheoremCTypeS_proved : MainTheoremCTypeSStatement := by
  have hlb : ∀ val ∈ { val : ℝ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ 5 ∧
      ∃ x : Finset (Fin r) → ℝ, InPr r x ∧ val = Psi (suppS r) Finset.univ x },
      (2 / 5 : ℝ) ≤ val := by
    rintro val ⟨r, hr1, hr5, x, hx, rfl⟩
    exact Psi_suppSr_ge_two_fifths hr1 hr5 hx
  have hmem : (290695477 / 626166288 : ℝ) ∈ { val : ℝ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ 5 ∧
      ∃ x : Finset (Fin r) → ℝ, InPr r x ∧ val = Psi (suppS r) Finset.univ x } :=
    ⟨5, by omega, by omega, witnessTypeS, witnessTypeS_inPr5, witnessTypeS_psi.symm⟩
  refine ⟨pConst_sq_lt_two_fifths,
    fun r hr1 hr5 x hx => Psi_suppSr_ge_two_fifths hr1 hr5 hx,
    le_csInf ⟨_, hmem⟩ hlb,
    csInf_le ⟨2 / 5, hlb⟩ hmem,
    by norm_num⟩

/-- **Headline Type `S` Combinatorial Reduction:**
    Every nonempty finite `s`-uniform indexed family `A` with `1 ≤ r ≤ 5` and `deficit A ≤ 2`
    satisfies `pConst ^ 2 ≤ hittingWeight s A`. -/
theorem typeS_weight_ge_p_sq {α : Type*} [DecidableEq α] {r s : ℕ}
    (hs : 1 ≤ s) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (A : Fin r → Finset α)
    (hU : IsUniform s A) (hdef : deficit A ≤ 2) :
    pConst ^ 2 ≤ hittingWeight s A := by
  have hne : AllNonempty A := isUniform_allNonempty hs hU
  have hS : ∀ c ∈ colorSet A, colorSupp A c ∈ suppS r := by
    intro c hc
    have hge1 : 1 ≤ (colorSupp A c).card := Finset.card_pos.mpr (colorSupp_nonempty_of_mem_colorSet hc)
    have hle3 : (colorSupp A c).card ≤ 3 := by
      by_contra hgt3
      have hge4 : 4 ≤ (colorSupp A c).card := by omega
      have hpick : ∀ i : Fin r, ∃ a, a ∈ A i := fun i => hne i
      choose f hf using hpick
      let T : Finset α := insert c ((Finset.univ \ colorSupp A c).image f)
      have hhits : ∀ i : Fin r, (T ∩ A i).Nonempty := fun i => by
        by_cases hi : i ∈ colorSupp A c
        · exact ⟨c, mem_inter.mpr ⟨mem_insert_self c _, (mem_filter.mp hi).2⟩⟩
        · exact ⟨f i, mem_inter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩, rfl⟩), hf i⟩⟩
      have htau_le : tau A ≤ T.card := tau_le_of_hits_all hhits
      have hT_le : T.card ≤ 1 + (r - (colorSupp A c).card) := by
        calc T.card ≤ ((Finset.univ \ colorSupp A c).image f).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ \ colorSupp A c).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = r - (colorSupp A c).card + 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          _ = 1 + (r - (colorSupp A c).card) := by omega
      have hle_r : (colorSupp A c).card ≤ r := le_trans (Finset.card_le_univ _) (by simp)
      unfold deficit at hdef; omega
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hge1, hle3⟩
  have hx : InPr r (supportWeights s A) := by
    refine ⟨fun S _ => supportWeights_nonneg s A S,
      supportWeights_row_sum_eq_one hs A hU (suppS r) hS,
      fun P hP hcov => ?_⟩
    have hpick : ∀ S ∈ P, ∃ c, c ∈ suppClass A S := fun S hSP => by
      have hpos : 0 < supportWeights s A S := (hP S hSP).2
      unfold supportWeights at hpos
      have hcpos : 0 < (suppClass A S).card := by
        by_contra h0; have h0' : (suppClass A S).card = 0 := by omega
        rw [h0'] at hpos; simp at hpos
      exact Finset.card_pos.mp hcpos
    choose g hg using hpick
    let T : Finset α := P.attach.image (fun S => g S.1 S.2)
    have hhits : ∀ i : Fin r, (T ∩ A i).Nonempty := fun i => by
      obtain ⟨S, hSP, hiS⟩ := mem_biUnion.mp (hcov (mem_univ i))
      have hgsupp : colorSupp A (g S hSP) = S := (mem_filter.mp (hg S hSP)).2
      have hgi : i ∈ colorSupp A (g S hSP) := hgsupp.symm ▸ hiS
      exact ⟨g S hSP, mem_inter.mpr ⟨mem_image.mpr ⟨⟨S, hSP⟩, mem_attach _ _, rfl⟩, (mem_filter.mp hgi).2⟩⟩
    have htau_le : tau A ≤ P.card := by
      calc tau A ≤ T.card := tau_le_of_hits_all hhits
        _ ≤ P.attach.card := Finset.card_image_le
        _ = P.card := Finset.card_attach
    unfold deficit at hdef; omega
  rw [hittingWeight_eq_Psi hs A (suppS r) hS]
  exact le_trans pConst_sq_lt_two_fifths.le (Psi_suppSr_ge_two_fifths hr1 hr5 hx)

/-- **Tightened Universal Type `S` Variational Lower Bound:**
    `52742254384411 / 120000000000000 ≤ OmegaS` (`≈ 0.4395187865 > (11/16) pConst = Ω_T`). -/
theorem OmegaS_ge_residual :
    (52742254384411 / 120000000000000 : ℝ) ≤ OmegaS := by
  have hlb : ∀ val ∈ { val : ℝ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ 5 ∧
      ∃ x : Finset (Fin r) → ℝ, InPr r x ∧ val = Psi (suppS r) Finset.univ x },
      (52742254384411 / 120000000000000 : ℝ) ≤ val := by
    rintro val ⟨r, hr1, hr5, x, hx, rfl⟩
    exact Psi_suppSr_ge_residual hr1 hr5 hx
  have hmem : (290695477 / 626166288 : ℝ) ∈ { val : ℝ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ 5 ∧
      ∃ x : Finset (Fin r) → ℝ, InPr r x ∧ val = Psi (suppS r) Finset.univ x } :=
    ⟨5, by omega, by omega, witnessTypeS, witnessTypeS_inPr5, witnessTypeS_psi.symm⟩
  exact le_csInf ⟨_, hmem⟩ hlb

/-- **Strict Separation of Type `S` over Type `T` (`(11/16) p < 52742254384411/120000000000000 ≤ Ω_S`):**
    Uses `e⁻¹ > 1 / 2.7182818286` (from `e < 2.7182818286` via `Real.exp_one_lt_d9`). -/
theorem eleven_sixteenths_pConst_lt_residual :
    (11 / 16 : ℝ) * pConst < (52742254384411 / 120000000000000 : ℝ) := by
  have hexp : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hinv : (1 / 2.7182818286 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) hexp
  unfold pConst
  linarith

/-- **Tightened Combinatorial Type `S` Weight Bound:**
    Every nonempty finite `s`-uniform indexed family `A` with `1 ≤ r ≤ 5` and `deficit A ≤ 2`
    satisfies `52742254384411 / 120000000000000 ≤ hittingWeight s A`. -/
theorem typeS_weight_ge_residual {α : Type*} [DecidableEq α] {r s : ℕ}
    (hs : 1 ≤ s) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (A : Fin r → Finset α)
    (hU : IsUniform s A) (hdef : deficit A ≤ 2) :
    (52742254384411 / 120000000000000 : ℝ) ≤ hittingWeight s A := by
  have hne : AllNonempty A := isUniform_allNonempty hs hU
  have hS : ∀ c ∈ colorSet A, colorSupp A c ∈ suppS r := by
    intro c hc
    have hge1 : 1 ≤ (colorSupp A c).card := Finset.card_pos.mpr (colorSupp_nonempty_of_mem_colorSet hc)
    have hle3 : (colorSupp A c).card ≤ 3 := by
      by_contra hgt3
      have hge4 : 4 ≤ (colorSupp A c).card := by omega
      have hpick : ∀ i : Fin r, ∃ a, a ∈ A i := fun i => hne i
      choose f hf using hpick
      let T : Finset α := insert c ((Finset.univ \ colorSupp A c).image f)
      have hhits : ∀ i : Fin r, (T ∩ A i).Nonempty := fun i => by
        by_cases hi : i ∈ colorSupp A c
        · exact ⟨c, mem_inter.mpr ⟨mem_insert_self c _, (mem_filter.mp hi).2⟩⟩
        · exact ⟨f i, mem_inter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩, rfl⟩), hf i⟩⟩
      have htau_le : tau A ≤ T.card := tau_le_of_hits_all hhits
      have hT_le : T.card ≤ 1 + (r - (colorSupp A c).card) := by
        calc T.card ≤ ((Finset.univ \ colorSupp A c).image f).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ \ colorSupp A c).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = r - (colorSupp A c).card + 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          _ = 1 + (r - (colorSupp A c).card) := by omega
      have hle_r : (colorSupp A c).card ≤ r := le_trans (Finset.card_le_univ _) (by simp)
      unfold deficit at hdef; omega
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hge1, hle3⟩
  have hx : InPr r (supportWeights s A) := by
    refine ⟨fun S _ => supportWeights_nonneg s A S,
      supportWeights_row_sum_eq_one hs A hU (suppS r) hS,
      fun P hP hcov => ?_⟩
    have hpick : ∀ S ∈ P, ∃ c, c ∈ suppClass A S := fun S hSP => by
      have hpos : 0 < supportWeights s A S := (hP S hSP).2
      unfold supportWeights at hpos
      have hcpos : 0 < (suppClass A S).card := by
        by_contra h0; have h0' : (suppClass A S).card = 0 := by omega
        rw [h0'] at hpos; simp at hpos
      exact Finset.card_pos.mp hcpos
    choose g hg using hpick
    let T : Finset α := P.attach.image (fun S => g S.1 S.2)
    have hhits : ∀ i : Fin r, (T ∩ A i).Nonempty := fun i => by
      obtain ⟨S, hSP, hiS⟩ := mem_biUnion.mp (hcov (mem_univ i))
      have hgsupp : colorSupp A (g S hSP) = S := (mem_filter.mp (hg S hSP)).2
      have hgi : i ∈ colorSupp A (g S hSP) := hgsupp.symm ▸ hiS
      exact ⟨g S hSP, mem_inter.mpr ⟨mem_image.mpr ⟨⟨S, hSP⟩, mem_attach _ _, rfl⟩, (mem_filter.mp hgi).2⟩⟩
    have htau_le : tau A ≤ P.card := by
      calc tau A ≤ T.card := tau_le_of_hits_all hhits
        _ ≤ P.attach.card := Finset.card_image_le
        _ = P.card := Finset.card_attach
    unfold deficit at hdef; omega
  rw [hittingWeight_eq_Psi hs A (suppS r) hS]
  exact Psi_suppSr_ge_residual hr1 hr5 hx

end TypeSMainAndBridge

end BipartiteChoice

namespace BipartiteChoice
theorem pad5_valid {r : ℕ} (h1 : 1≤r) (h5 : r≤5)
    {x : Finset (Fin r) → ℝ} (hx : InPr r x) : InPr 5 (pad5 h5 x) :=
  pad5_InPr5 h1 h5 hx

theorem pad5_preserves_weight {r : ℕ} (h5 : r≤5) (x : Finset (Fin r) → ℝ) :
    Psi (suppS 5) Finset.univ (pad5 h5 x) = Psi (suppS r) Finset.univ x :=
  Psi_pad5_eq h5 x
end BipartiteChoice
