import BipartiteChoice.Core
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace XILONAI.DeficitOne
open Finset BipartiteChoice
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

noncomputable def sigma (m : ℕ) : ℝ := 1-((m:ℝ)/(m+1:ℝ))^(m+1)

open Real

/- AM-GM replay adapted from Mathlib.Analysis.MeanInequalities (Apache 2.0). -/
private theorem prod_rpow_local {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i∈s,0≤f i) (a : ℝ) :
    (∏ i∈s,f i)^a = ∏ i∈s,f i ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [prod_insert hk,prod_insert hk,mul_rpow (h k (mem_insert_self ..))
      (prod_nonneg fun i hi => h i (mem_insert_of_mem hi)),ih (fun i hi => h i (mem_insert_of_mem hi))]

private theorem local_amgm_weighted {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw' : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ^ w i ≤ ∑ i ∈ s, w i * z i := by
  -- If some number `z i` equals zero and has non-zero weight, then LHS is 0 and RHS is nonnegative.
  by_cases! A : ∃ i ∈ s, z i = 0 ∧ w i ≠ 0
  · rcases A with ⟨i, his, hzi, hwi⟩
    rw [prod_eq_zero his]
    · exact sum_nonneg fun j hj => mul_nonneg (hw j hj) (hz j hj)
    · rw [hzi]
      exact zero_rpow hwi
  -- If all numbers `z i` with non-zero weight are positive, then we apply Jensen's inequality
  -- for `exp` and numbers `log (z i)` with weights `w i`.
  · have := convexOn_exp.map_sum_le hw hw' fun i _ => Set.mem_univ <| log (z i)
    simp only [exp_sum, smul_eq_mul, mul_comm (w _) (log _)] at this
    convert! this using 1 <;> [apply prod_congr rfl; apply sum_congr rfl] <;> intro i hi
    · rcases eq_or_lt_of_le (hz i hi) with hz | hz
      · simp [A i hi hz.symm]
      · exact rpow_def_of_pos hz _
    · rcases eq_or_lt_of_le (hz i hi) with hz | hz
      · simp [A i hi hz.symm]
      · rw [exp_log hz]

/-- **AM-GM inequality**: The geometric mean is less than or equal to the arithmetic mean. -/
private theorem local_amgm {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : 0 < ∑ i ∈ s, w i) (hz : ∀ i ∈ s, 0 ≤ z i) :
    (∏ i ∈ s, z i ^ w i) ^ (∑ i ∈ s, w i)⁻¹ ≤ (∑ i ∈ s, w i * z i) / (∑ i ∈ s, w i) := by
  convert local_amgm_weighted s (fun i => (w i) / ∑ i ∈ s, w i) z ?_ ?_ hz
  · rw [prod_rpow_local _ _ (fun i hi => rpow_nonneg (hz _ hi) _) _]
    refine Finset.prod_congr rfl (fun _ ih => ?_)
    rw [div_eq_mul_inv, rpow_mul (hz _ ih)]
  · simp_rw [div_eq_mul_inv, mul_assoc, mul_comm, ← mul_assoc, ← Finset.sum_mul, mul_comm]
  · exact fun _ hi => div_nonneg (hw _ hi) (le_of_lt hw')
  · simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (by linarith)

/- The counting proof up to hW_formula is adapted from Yoon-Jong Lee,
BipartiteChoice/Core.lean (MIT), pinned commit b9f1a6c6117eb2aa4eee74e20d4cdba672a55579.
The final step keeps the finite AM-GM bound of Allagan et al., Lemma 7.1. -/
theorem star_weight_ge_sigma {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (hU : IsUniform s A) (c₀ : Fin r)
    (hstar : ∀ i j : Fin r, (intersectionGraph A).Adj i j → i = c₀ ∨ j = c₀) :
    sigma (r-1) ≤ hittingWeight s A := by
  have hdisj_leaves : ∀ i j : Fin r, i ≠ c₀ → j ≠ c₀ → i ≠ j → Disjoint (A i) (A j) := by
    intro i j hi hj hij
    by_contra hnd
    rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
    rcases hstar i j ⟨hij, hnd⟩ with rfl | rfl
    · exact hi rfl
    · exact hj rfl
  let L := { i : Fin r // i ≠ c₀ }
  have hr1 : 1 ≤ r := by have := c₀.isLt; omega
  have hL_card : Fintype.card L = r - 1 := by
    have heq : Fintype.card L = (Finset.univ.erase c₀).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun x => ⟨x.1, mem_erase.mpr ⟨x.2, mem_univ _⟩⟩,
        fun x => ⟨x.1, (mem_erase.mp x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
    rw [heq, card_erase_of_mem (mem_univ c₀), card_univ, Fintype.card_fin]
  let AllLeaf : Finset (∀ i : L, α) := Fintype.piFinset (fun i : L => A i.1)
  let MissCenter : Finset (∀ i : L, α) := Fintype.piFinset (fun i : L => A i.1 \ A c₀)
  let P₀ : Finset α := A c₀ \ (Finset.univ.erase c₀).biUnion A
  have hMiss_sub : MissCenter ⊆ AllLeaf := by
    intro f hf; rw [Fintype.mem_piFinset] at hf ⊢
    exact fun i => (mem_sdiff.mp (hf i)).1
  let imgOf (f : ∀ i : L, α) : Finset α := Finset.univ.image f
  have himg_inj : ∀ f ∈ AllLeaf, Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    have hdi := hdisj_leaves i.1 j.1 i.2 j.2 (fun h => hne (Subtype.ext h))
    exact Finset.disjoint_left.mp hdi (Fintype.mem_piFinset.mp hf i)
      (hij ▸ Fintype.mem_piFinset.mp hf j)
  have himg_card : ∀ f ∈ AllLeaf, (imgOf f).card = r - 1 := fun f hf => by
    rw [card_image_of_injective _ (himg_inj f hf), card_univ, hL_card]
  have himg_eq_imp : ∀ f ∈ AllLeaf, ∀ g ∈ AllLeaf, imgOf f = imgOf g → f = g := by
    intro f hf g hg heq
    funext i
    have hmem : f i ∈ imgOf g := heq ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩
    obtain ⟨j, _, hj⟩ := mem_image.mp hmem
    by_cases hij : i = j
    · exact hij ▸ hj.symm
    · have hdi := hdisj_leaves i.1 j.1 i.2 j.2 (fun h => hij (Subtype.ext h))
      exact (Finset.disjoint_left.mp hdi (Fintype.mem_piFinset.mp hf i)
        (hj ▸ Fintype.mem_piFinset.mp hg j)).elim
  have himg_inter_leaf : ∀ f ∈ AllLeaf, ∀ i : L, imgOf f ∩ A i.1 = {f i} := by
    intro f hf i; ext x; simp only [imgOf, mem_inter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hxA⟩
      by_cases hij : j = i
      · exact hij ▸ rfl
      · exact (Finset.disjoint_left.mp (hdisj_leaves j.1 i.1 j.2 i.2 (fun h => hij (Subtype.ext h)))
          (Fintype.mem_piFinset.mp hf j) hxA).elim
    · rintro rfl; exact ⟨⟨i, rfl⟩, Fintype.mem_piFinset.mp hf i⟩
  let Type1 : Finset (Finset α) := (AllLeaf \ MissCenter).image imgOf
  let Type2 : Finset (Finset α) := (P₀ ×ˢ MissCenter).image (fun p => insert p.1 (imgOf p.2))
  have hT1_sub : Type1 ⊆ minimalHittingSets A := by
    intro T hT; obtain ⟨f, hf, rfl⟩ := mem_image.mp hT
    obtain ⟨hfAll, hfNotMiss⟩ := mem_sdiff.mp hf
    rw [Fintype.mem_piFinset] at hfNotMiss; push Not at hfNotMiss
    obtain ⟨i₀, hi₀⟩ := hfNotMiss
    have hfi₀_in_c0 : f i₀ ∈ A c₀ := by
      by_contra hnot
      exact hi₀ (mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hfAll i₀, hnot⟩)
    rw [mem_minimalHittingSets_iff_private]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨i.1, mem_univ _, Fintype.mem_piFinset.mp hfAll i⟩
    · intro i
      by_cases hic : i = c₀
      · exact ⟨f i₀, mem_inter.mpr ⟨mem_image.mpr ⟨i₀, mem_univ _, rfl⟩, hic ▸ hfi₀_in_c0⟩⟩
      · exact ⟨f ⟨i, hic⟩, mem_inter.mpr ⟨mem_image.mpr ⟨⟨i, hic⟩, mem_univ _, rfl⟩,
          Fintype.mem_piFinset.mp hfAll ⟨i, hic⟩⟩⟩
    · intro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨i.1, himg_inter_leaf f hfAll i⟩
  have hT2_sub : Type2 ⊆ minimalHittingSets A := by
    intro T hT; obtain ⟨⟨p, f⟩, hpf, rfl⟩ := mem_image.mp hT
    obtain ⟨hp, hfMiss⟩ := mem_product.mp hpf
    dsimp only at hp hfMiss ⊢
    have hfAll : f ∈ AllLeaf := hMiss_sub hfMiss
    have hp_in_c0 : p ∈ A c₀ := (mem_sdiff.mp hp).1
    have hp_not_leaf : ∀ i : L, p ∉ A i.1 := by
      intro i hpA
      exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩, hpA⟩)
    have hf_not_c0 : ∀ i : L, f i ∉ A c₀ := fun i => (mem_sdiff.mp (Fintype.mem_piFinset.mp hfMiss i)).2
    rw [mem_minimalHittingSets_iff_private]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact mem_biUnion.mpr ⟨c₀, mem_univ _, hp_in_c0⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hx'
        exact mem_biUnion.mpr ⟨i.1, mem_univ _, Fintype.mem_piFinset.mp hfAll i⟩
    · intro i
      by_cases hic : i = c₀
      · exact ⟨p, mem_inter.mpr ⟨mem_insert_self _ _, hic ▸ hp_in_c0⟩⟩
      · exact ⟨f ⟨i, hic⟩, mem_inter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨⟨i, hic⟩, mem_univ _, rfl⟩),
          Fintype.mem_piFinset.mp hfAll ⟨i, hic⟩⟩⟩
    · intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · refine ⟨c₀, Finset.ext fun y => ?_⟩
        simp only [mem_inter, mem_insert, mem_singleton, imgOf, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨rfl | ⟨i, rfl⟩, hyA⟩
          · rfl
          · exact (hf_not_c0 i hyA).elim
        · rintro rfl; exact ⟨Or.inl rfl, hp_in_c0⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hx'
        refine ⟨i.1, Finset.ext fun y => ?_⟩
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | hyimg, hyA⟩
          · exact (hp_not_leaf i hyA).elim
          · exact mem_singleton.mp (himg_inter_leaf f hfAll i ▸ mem_inter.mpr ⟨hyimg, hyA⟩)
        · rintro rfl
          exact ⟨Or.inr (mem_image.mpr ⟨i, mem_univ _, rfl⟩), Fintype.mem_piFinset.mp hfAll i⟩
  have hT12_disj : Disjoint Type1 Type2 := by
    rw [Finset.disjoint_left]; intro T h1 h2
    obtain ⟨f, hf, rfl⟩ := mem_image.mp h1
    obtain ⟨⟨p, g⟩, hpg, heq⟩ := mem_image.mp h2
    obtain ⟨hp, _⟩ := mem_product.mp hpg; dsimp only at hp heq
    have hpT : p ∈ imgOf f := heq ▸ mem_insert_self p (imgOf g)
    obtain ⟨i, _, hi⟩ := mem_image.mp hpT
    exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩,
      hi ▸ Fintype.mem_piFinset.mp (mem_sdiff.mp hf).1 i⟩)
  have hW_ge : hittingWeight s A ≥
      (∑ T ∈ Type1, ((s : ℝ) ^ T.card)⁻¹) + (∑ T ∈ Type2, ((s : ℝ) ^ T.card)⁻¹) := by
    unfold hittingWeight
    rw [← sum_union hT12_disj]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hT1_sub hT2_sub) (fun _ _ _ => by positivity)
  have hT1_val : ∑ T ∈ Type1, ((s : ℝ) ^ T.card)⁻¹ =
      ((AllLeaf.card : ℝ) - (MissCenter.card : ℝ)) * ((s : ℝ) ^ (r - 1))⁻¹ := by
    rw [sum_image (fun f hf g hg heq => himg_eq_imp f (mem_sdiff.mp hf).1 g (mem_sdiff.mp hg).1 heq)]
    have hcongr : ∑ f ∈ AllLeaf \ MissCenter, ((s : ℝ) ^ (imgOf f).card)⁻¹ =
        ∑ _f ∈ AllLeaf \ MissCenter, ((s : ℝ) ^ (r - 1))⁻¹ :=
      sum_congr rfl (fun f hf => by rw [himg_card f (mem_sdiff.mp hf).1])
    rw [hcongr, sum_const, nsmul_eq_mul, card_sdiff_of_subset hMiss_sub,
        Nat.cast_sub (card_le_card hMiss_sub)]
  have hT2_val : ∑ T ∈ Type2, ((s : ℝ) ^ T.card)⁻¹ =
      (P₀.card : ℝ) * (MissCenter.card : ℝ) * ((s : ℝ) ^ r)⁻¹ := by
    have h_inj2 : ∀ p₁ ∈ P₀ ×ˢ MissCenter, ∀ p₂ ∈ P₀ ×ˢ MissCenter,
        insert p₁.1 (imgOf p₁.2) = insert p₂.1 (imgOf p₂.2) → p₁ = p₂ := by
      rintro ⟨p₁, f₁⟩ h1 ⟨p₂, f₂⟩ h2 heq
      obtain ⟨hp1, hf1⟩ := mem_product.mp h1; obtain ⟨hp2, hf2⟩ := mem_product.mp h2
      dsimp only at hp1 hf1 hp2 hf2 heq
      have hp1_eq : p₁ = p₂ := by
        have hmem : p₁ ∈ insert p₂ (imgOf f₂) := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hmem with rfl | himg
        · rfl
        · obtain ⟨i, _, hi⟩ := mem_image.mp himg
          exact ((mem_sdiff.mp hp1).2 (mem_biUnion.mpr ⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩,
            hi ▸ Fintype.mem_piFinset.mp (hMiss_sub hf2) i⟩)).elim
      subst hp1_eq
      have hp1_not1 : p₁ ∉ imgOf f₁ := by
        intro h; obtain ⟨i, _, hi⟩ := mem_image.mp h
        exact (mem_sdiff.mp hp1).2 (mem_biUnion.mpr ⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩,
          hi ▸ Fintype.mem_piFinset.mp (hMiss_sub hf1) i⟩)
      have hp1_not2 : p₁ ∉ imgOf f₂ := by
        intro h; obtain ⟨i, _, hi⟩ := mem_image.mp h
        exact (mem_sdiff.mp hp1).2 (mem_biUnion.mpr ⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩,
          hi ▸ Fintype.mem_piFinset.mp (hMiss_sub hf2) i⟩)
      have himg_eq : imgOf f₁ = imgOf f₂ := by
        have h := congrArg (fun S => S.erase p₁) heq
        rwa [erase_insert hp1_not1, erase_insert hp1_not2] at h
      exact Prod.ext rfl (himg_eq_imp f₁ (hMiss_sub hf1) f₂ (hMiss_sub hf2) himg_eq)
    rw [sum_image h_inj2]
    have hcongr : ∑ p ∈ P₀ ×ˢ MissCenter, ((s : ℝ) ^ (insert p.1 (imgOf p.2)).card)⁻¹ =
        ∑ _p ∈ P₀ ×ˢ MissCenter, ((s : ℝ) ^ r)⁻¹ := by
      refine sum_congr rfl (fun ⟨p, f⟩ hpf => ?_)
      obtain ⟨hp, hf⟩ := mem_product.mp hpf; dsimp only at hp hf ⊢
      have hp_not : p ∉ imgOf f := by
        intro h; obtain ⟨i, _, hi⟩ := mem_image.mp h
        exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨i.1, mem_erase.mpr ⟨i.2, mem_univ _⟩,
          hi ▸ Fintype.mem_piFinset.mp (hMiss_sub hf) i⟩)
      rw [card_insert_of_notMem hp_not, himg_card f (hMiss_sub hf), Nat.sub_add_cancel hr1]
    rw [hcongr, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
  have hs_pos : (0 : ℝ) < s := by positivity
  have hAll_card : (AllLeaf.card : ℝ) = (s : ℝ) ^ (r - 1) := by
    rw [Fintype.card_piFinset]
    have hprod : ∏ i : L, (A i.1).card = s ^ (r - 1) := by
      rw [prod_congr rfl (fun i _ => hU i.1), prod_const, card_univ, hL_card]
    rw [hprod, Nat.cast_pow]
  let si : L → ℝ := fun i => ((A c₀ ∩ A i.1).card : ℝ) / (s : ℝ)
  have hMiss_ratio : (MissCenter.card : ℝ) * ((s : ℝ) ^ (r - 1))⁻¹ = ∏ i : L, (1 - si i) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hpow : ((s : ℝ) ^ (r - 1))⁻¹ = ∏ _i : L, (s : ℝ)⁻¹ := by
      rw [prod_const, card_univ, hL_card, inv_pow]
    rw [hpow, ← prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    have hsub_inter : A c₀ ∩ A i.1 ⊆ A i.1 := inter_subset_right
    have hcard_sdiff : (A i.1 \ A c₀).card = s - (A c₀ ∩ A i.1).card := by
      have h1 : A i.1 \ A c₀ = A i.1 \ (A c₀ ∩ A i.1) := by
        ext x; simp [Finset.mem_sdiff]
      rw [h1, card_sdiff_of_subset hsub_inter, hU i.1]
    have hle_s : (A c₀ ∩ A i.1).card ≤ s := by
      rw [← hU i.1]; exact card_le_card hsub_inter
    rw [hcard_sdiff, Nat.cast_sub hle_s]
    simp only [si]; field_simp [hs_pos.ne']
  let z : ℝ := ∑ i : L, si i
  have hP0_ratio : (P₀.card : ℝ) * (s : ℝ)⁻¹ = 1 - z := by
    have hU_sub : Finset.univ.biUnion (fun i : L => A c₀ ∩ A i.1) ⊆ A c₀ :=
      biUnion_subset.mpr (fun _ _ => inter_subset_left)
    have hP0_eq : P₀ = A c₀ \ Finset.univ.biUnion (fun i : L => A c₀ ∩ A i.1) := by
      ext x; simp only [P₀, Finset.mem_sdiff, mem_biUnion, mem_erase, mem_univ, and_true,
        true_and, mem_inter]
      exact ⟨fun ⟨hx0, hn⟩ => ⟨hx0, fun ⟨i, _, hxi⟩ => hn ⟨i.1, i.2, hxi⟩⟩,
             fun ⟨hx0, hn⟩ => ⟨hx0, fun ⟨i, hi, hxi⟩ => hn ⟨⟨i, hi⟩, hx0, hxi⟩⟩⟩
    have hdisj_I : Set.PairwiseDisjoint (↑(Finset.univ : Finset L)) (fun i : L => A c₀ ∩ A i.1) := by
      intro i _ j _ hij
      exact Disjoint.mono inter_subset_right inter_subset_right
        (hdisj_leaves i.1 j.1 i.2 j.2 (fun h => hij (Subtype.ext h)))
    have hU_card : (Finset.univ.biUnion (fun i : L => A c₀ ∩ A i.1)).card =
        ∑ i : L, (A c₀ ∩ A i.1).card := card_biUnion hdisj_I
    have hle_c0 : ∑ i : L, (A c₀ ∩ A i.1).card ≤ s := by
      rw [← hU c₀, ← hU_card]; exact card_le_card hU_sub
    rw [hP0_eq, card_sdiff_of_subset hU_sub, hU c₀, hU_card, Nat.cast_sub hle_c0, Nat.cast_sum]
    simp only [z, si, div_eq_mul_inv, ← Finset.sum_mul, sub_mul, mul_inv_cancel₀ hs_pos.ne']
  have hW_formula :
      ((AllLeaf.card : ℝ) - (MissCenter.card : ℝ)) * ((s : ℝ) ^ (r - 1))⁻¹ +
      (P₀.card : ℝ) * (MissCenter.card : ℝ) * ((s : ℝ) ^ r)⁻¹ =
      1 - z * ∏ i : L, (1 - si i) := by
    have hpow_r : ((s : ℝ) ^ r)⁻¹ = (s : ℝ)⁻¹ * ((s : ℝ) ^ (r - 1))⁻¹ := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_inv, mul_comm]
    rw [sub_mul, hAll_card, mul_inv_cancel₀ (by positivity), hMiss_ratio, hpow_r]
    have h2 : (P₀.card : ℝ) * (MissCenter.card : ℝ) * ((s : ℝ)⁻¹ * ((s : ℝ) ^ (r - 1))⁻¹) =
        ((P₀.card : ℝ) * (s : ℝ)⁻¹) * ((MissCenter.card : ℝ) * ((s : ℝ) ^ (r - 1))⁻¹) := by ring
    rw [h2, hP0_ratio, hMiss_ratio]
    ring
  let f : Option L → ℝ := fun i => i.elim z (fun i => 1-si i)
  have f_nonneg (i : Option L) : 0 ≤ f i := by
    cases i with
    | none => exact sum_nonneg (fun j _ => by positivity)
    | some j =>
      have hle : (A c₀ ∩ A j.1).card ≤ s := by
        rw [← hU j.1]
        exact card_le_card inter_subset_right
      change 0 ≤ 1 - ((A c₀ ∩ A j.1).card:ℝ)/s
      exact sub_nonneg.mpr ((div_le_iff₀ hs_pos).mpr (by exact_mod_cast hle.trans_eq (one_mul s).symm))
  let m := r-1
  have Ecard : Fintype.card (Option L)=m+1 := by simp [m,hL_card]
  have sumf : (∑ i,f i)=(m:ℝ) := by
    rw [Fintype.sum_option]
    change z + (∑ i : L, (1-si i)) = _
    rw [sum_sub_distrib]
    simp [z,m,hL_card]
  have ge := local_amgm (univ : Finset (Option L)) (fun _ => (1:ℝ)) f
    (by simp) (by simp [Ecard]; positivity) (fun i _ => f_nonneg i)
  simp only [Real.rpow_one,Finset.sum_const,one_mul,nsmul_eq_mul,mul_one,card_univ,Ecard,sumf] at ge
  have geP : (∏ i,f i) ≤ ((m:ℝ)/(m+1:ℝ))^(m+1) := by
    have H := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => f_nonneg i) _) ge (m+1)
    rw [Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => f_nonneg i) (by omega)] at H
    simpa only [Nat.cast_add,Nat.cast_one] using H
  rw [Fintype.prod_option] at geP
  change z * (∏ i : L,(1-si i)) ≤ _ at geP
  have H := sub_le_sub_left geP (1:ℝ)
  rw [←hW_formula] at H
  rw [hT1_val,hT2_val] at hW_ge
  exact H.trans hW_ge

#print axioms star_weight_ge_sigma
end XILONAI.DeficitOne
