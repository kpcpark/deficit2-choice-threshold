import BipartiteChoice.TypeCCont

/-!
# BipartiteChoice — Module 2b: Combinatorial Type `C` Sharp Bound `W_s ≥ p²` (`BipartiteChoice/TypeC.lean`)

First-principles Lean 4.36.0 formalization of `Theorem 7.7` (`thm:classa`) from
`arXiv:2612.00371v1` (Allagan et al., 30 Nov 2026): every `s`-uniform family (`s ≥ 1`)
whose intersection graph has a vertex cover of size at most `2` (Type `C`) satisfies
`W_s(A) ≥ (1 - e⁻¹)²`.

Imports and transitively re-exports `BipartiteChoice/TypeCCont.lean` (continuous overlap
reduction, light-block splitting, delayed-freeze finite-step loop, and `c ≤ 0` branch),
and proves the combinatorial 6-subfamily lower bound for `eq:classa` together with
`two_centers_over_disjoint_weight_ge_p_sq` and headline `typeC_weight_ge_p_sq`.
-/

namespace BipartiteChoice

open Finset

section CombinatorialTypeC

variable {α : Type*} [DecidableEq α]

private lemma list_finRange_sum {m : ℕ} (g : Fin m → ℝ) :
    ((List.finRange m).map g).sum = ∑ i : Fin m, g i := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe,
      ← Finset.sum_mk _ (Multiset.coe_nodup.mpr (List.nodup_finRange m))]
  congr 1

private lemma list_finRange_prod {m : ℕ} (g : Fin m → ℝ) :
    ((List.finRange m).map g).prod = ∏ i : Fin m, g i := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe,
      ← Finset.prod_mk _ (Multiset.coe_nodup.mpr (List.nodup_finRange m))]
  congr 1

private lemma listE_map_nodup {ι : Type*} [DecidableEq ι] (l : List ι) (hl : l.Nodup)
    (f : ι → BlockData) :
    listE (l.map f) =
      ∑ i ∈ l.toFinset, (f i).α * (f i).β * ∏ j ∈ l.toFinset.erase i, (f j).ρ := by
  induction l with
  | nil => simp [listE]
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    have ha_fs : a ∉ rest.toFinset := by simpa using ha
    have hP0_rest : listP0 (rest.map f) = ∏ j ∈ rest.toFinset, (f j).ρ := by
      unfold listP0
      rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe,
          ← Finset.prod_mk _ (Multiset.coe_nodup.mpr hrest)]
      congr 1; ext x; simp
    simp only [List.map_cons, listE, ih hrest, hP0_rest, List.toFinset_cons]
    rw [Finset.sum_insert ha_fs, Finset.erase_insert ha_fs, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha_fs (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha_fs])]
    ring

private lemma listE_finRange {m : ℕ} (f : Fin m → BlockData) :
    listE ((List.finRange m).map f) =
      ∑ i : Fin m, (f i).α * (f i).β * ∏ j ∈ Finset.univ.erase i, (f j).ρ := by
  have h := listE_map_nodup (List.finRange m) (List.nodup_finRange m) f
  have hfs : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  simpa [hfs] using h

omit [DecidableEq α] in
private lemma sum_const_card_weight {S : Finset (Finset α)} {s k : ℕ}
    (hcard : ∀ H ∈ S, H.card = k) :
    ∑ H ∈ S, ((s : ℝ) ^ H.card)⁻¹ = (S.card : ℝ) * ((s : ℝ) ^ k)⁻¹ := by
  rw [Finset.sum_congr rfl (fun H hH => by rw [hcard H hH]), Finset.sum_const, nsmul_eq_mul]

private noncomputable def blockOf {m s : ℕ} (hs : 1 ≤ s) (B : Fin m → Finset α)
    (A₀ D₀ : Finset α) (hB : ∀ i, (B i).card = s) (i : Fin m) : BlockData where
  α := (((B i ∩ A₀) \ D₀).card : ℝ) / (s : ℝ)
  β := (((B i ∩ D₀) \ A₀).card : ℝ) / (s : ℝ)
  γ := ((B i ∩ A₀ ∩ D₀).card : ℝ) / (s : ℝ)
  ρ := ((B i \ (A₀ ∪ D₀)).card : ℝ) / (s : ℝ)
  hα := by positivity
  hβ := by positivity
  hγ := by positivity
  hρ := by positivity
  hsum := by
    have hs0 : (s : ℝ) ≠ 0 := by positivity
    have h1 : ((B i ∩ A₀) \ D₀).card + (B i ∩ A₀ ∩ D₀).card = (B i ∩ A₀).card :=
      Finset.card_sdiff_add_card_inter (B i ∩ A₀) D₀
    have h2 : (B i ∩ A₀).card + ((B i ∩ D₀) \ A₀).card = (B i ∩ (A₀ ∪ D₀)).card := by
      have hun : (B i ∩ A₀) ∪ ((B i ∩ D₀) \ A₀) = B i ∩ (A₀ ∪ D₀) := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hd : Disjoint (B i ∩ A₀) ((B i ∩ D₀) \ A₀) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
      rw [← Finset.card_union_of_disjoint hd, hun]
    have h3 : (B i \ (A₀ ∪ D₀)).card + (B i ∩ (A₀ ∪ D₀)).card = s := by
      rw [Finset.card_sdiff_add_card_inter, hB i]
    have hnat : ((B i ∩ A₀) \ D₀).card + ((B i ∩ D₀) \ A₀).card +
        (B i ∩ A₀ ∩ D₀).card + (B i \ (A₀ ∪ D₀)).card = s := by omega
    have hcast : (((B i ∩ A₀) \ D₀).card : ℝ) + (((B i ∩ D₀) \ A₀).card : ℝ) +
        ((B i ∩ A₀ ∩ D₀).card : ℝ) + ((B i \ (A₀ ∪ D₀)).card : ℝ) = (s : ℝ) := by
      exact_mod_cast hnat
    field_simp [hs0]; linarith

private lemma blockOf_x {m s : ℕ} (hs : 1 ≤ s) (B : Fin m → Finset α)
    (A₀ D₀ : Finset α) (hB : ∀ i, (B i).card = s) (i : Fin m) :
    (blockOf hs B A₀ D₀ hB i).x = ((B i ∩ A₀).card : ℝ) / (s : ℝ) := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have h1 : ((B i ∩ A₀) \ D₀).card + (B i ∩ A₀ ∩ D₀).card = (B i ∩ A₀).card :=
    Finset.card_sdiff_add_card_inter (B i ∩ A₀) D₀
  have hc : (((B i ∩ A₀) \ D₀).card : ℝ) + ((B i ∩ A₀ ∩ D₀).card : ℝ) = ((B i ∩ A₀).card : ℝ) := by
    exact_mod_cast h1
  unfold BlockData.x blockOf; dsimp; field_simp [hs0]; linarith

private lemma blockOf_y {m s : ℕ} (hs : 1 ≤ s) (B : Fin m → Finset α)
    (A₀ D₀ : Finset α) (hB : ∀ i, (B i).card = s) (i : Fin m) :
    (blockOf hs B A₀ D₀ hB i).y = ((B i ∩ D₀).card : ℝ) / (s : ℝ) := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have h1 : ((B i ∩ D₀) \ A₀).card + (B i ∩ A₀ ∩ D₀).card = (B i ∩ D₀).card := by
    have : B i ∩ D₀ ∩ A₀ = B i ∩ A₀ ∩ D₀ := by ext x; simp only [mem_inter]; tauto
    rw [← this]; exact Finset.card_sdiff_add_card_inter (B i ∩ D₀) A₀
  have hc : (((B i ∩ D₀) \ A₀).card : ℝ) + ((B i ∩ A₀ ∩ D₀).card : ℝ) = ((B i ∩ D₀).card : ℝ) := by
    exact_mod_cast h1
  unfold BlockData.y blockOf; dsimp; field_simp [hs0]; linarith

private lemma blockOf_one_sub_x {m s : ℕ} (hs : 1 ≤ s) (B : Fin m → Finset α)
    (A₀ D₀ : Finset α) (hB : ∀ i, (B i).card = s) (i : Fin m) :
    1 - (blockOf hs B A₀ D₀ hB i).x = ((B i \ A₀).card : ℝ) / (s : ℝ) := by
  rw [blockOf_x]
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have h1 : (B i \ A₀).card + (B i ∩ A₀).card = s := by
    rw [Finset.card_sdiff_add_card_inter, hB i]
  have hc : ((B i \ A₀).card : ℝ) + ((B i ∩ A₀).card : ℝ) = (s : ℝ) := by exact_mod_cast h1
  field_simp [hs0]; linarith

private lemma blockOf_one_sub_y {m s : ℕ} (hs : 1 ≤ s) (B : Fin m → Finset α)
    (A₀ D₀ : Finset α) (hB : ∀ i, (B i).card = s) (i : Fin m) :
    1 - (blockOf hs B A₀ D₀ hB i).y = ((B i \ D₀).card : ℝ) / (s : ℝ) := by
  rw [blockOf_y]
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have h1 : (B i \ D₀).card + (B i ∩ D₀).card = s := by
    rw [Finset.card_sdiff_add_card_inter, hB i]
  have hc : ((B i \ D₀).card : ℝ) + ((B i ∩ D₀).card : ℝ) = (s : ℝ) := by exact_mod_cast h1
  field_simp [hs0]; linarith

private lemma append_hit_mk {m : ℕ} (B : Fin m → Finset α) (A₀ D₀ H : Finset α)
    (hsub : H ⊆ Finset.univ.biUnion B ∪ A₀ ∪ D₀)
    (hBi : ∀ i : Fin m, (H ∩ B i).Nonempty) (hHA : (H ∩ A₀).Nonempty) (hHD : (H ∩ D₀).Nonempty) :
    IsHittingSet (Fin.append B ![A₀, D₀]) H := by
  refine ⟨Subset.trans hsub ?_, fun idx => Fin.addCases
    (fun i => by rw [Fin.append_left]; exact hBi i)
    (fun j => by fin_cases j <;> [simpa using hHA; simpa using hHD]) idx⟩
  intro x hx
  simp only [colorSet, mem_biUnion, mem_univ, true_and, mem_union] at hx ⊢
  rcases hx with (⟨i, hi⟩ | hA) | hD
  · exact ⟨Fin.castAdd 2 i, by rw [Fin.append_left]; exact hi⟩
  · exact ⟨Fin.natAdd m 0, by rw [Fin.append_right]; exact hA⟩
  · exact ⟨Fin.natAdd m 1, by rw [Fin.append_right]; exact hD⟩

private lemma multSet_props {m : ℕ} (B : Fin m → Finset α) (A₀ D₀ : Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    let U := Finset.univ.biUnion B
    let multSet (i : Fin m) : Finset (Finset α) :=
      (((B i ∩ A₀) \ D₀) ×ˢ (((B i ∩ D₀) \ A₀) ×ˢ
        Fintype.piFinset (fun j : {j : Fin m // j ≠ i} => B j.1 \ (A₀ ∪ D₀)))).image
        (fun p => insert p.1 (insert p.2.1 (Finset.univ.image p.2.2)))
    let S_mult := Finset.univ.biUnion multSet
    S_mult ⊆ minimalHittingSets (Fin.append B ![A₀, D₀]) ∧
    (∀ H ∈ S_mult, H \ U = ∅ ∧ H.card = m + 1) ∧
    S_mult.card = ∑ i : Fin m, ((B i ∩ A₀) \ D₀).card * ((B i ∩ D₀) \ A₀).card *
      ∏ j ∈ Finset.univ.erase i, (B j \ (A₀ ∪ D₀)).card := by
  classical
  intro U multSet S_mult
  have hF_A : Fin.append B ![A₀, D₀] (Fin.natAdd m 0) = A₀ := by simp
  have hF_D : Fin.append B ![A₀, D₀] (Fin.natAdd m 1) = D₀ := by simp
  have hdec : ∀ (i : Fin m) (p : α × α × ({j : Fin m // j ≠ i} → α)),
      p.1 ∈ (B i ∩ A₀) \ D₀ → p.2.1 ∈ (B i ∩ D₀) \ A₀ →
      p.2.2 ∈ Fintype.piFinset (fun j : {j : Fin m // j ≠ i} => B j.1 \ (A₀ ∪ D₀)) →
      let H := insert p.1 (insert p.2.1 (Finset.univ.image p.2.2))
      H ⊆ U ∧ H.card = m + 1 ∧ H ∩ A₀ = {p.1} ∧ H ∩ D₀ = {p.2.1} ∧
      H ∩ B i = {p.1, p.2.1} ∧ p.1 ≠ p.2.1 ∧
      ∀ j : {j : Fin m // j ≠ i}, H ∩ B j.1 = {p.2.2 j} := by
    intro i ⟨a, d, g⟩ ha hd hg H
    have haB : a ∈ B i := (mem_inter.mp (mem_sdiff.mp ha).1).1
    have haA : a ∈ A₀ := (mem_inter.mp (mem_sdiff.mp ha).1).2
    have haD : a ∉ D₀ := (mem_sdiff.mp ha).2
    have hdB : d ∈ B i := (mem_inter.mp (mem_sdiff.mp hd).1).1
    have hdD : d ∈ D₀ := (mem_inter.mp (mem_sdiff.mp hd).1).2
    have hdA : d ∉ A₀ := (mem_sdiff.mp hd).2
    have had : a ≠ d := fun h => hdA (h ▸ haA)
    have hgm : ∀ j : {j : Fin m // j ≠ i}, g j ∈ B j.1 ∧ g j ∉ A₀ ∧ g j ∉ D₀ := fun j => by
      have hm := mem_sdiff.mp (Fintype.mem_piFinset.mp hg j)
      exact ⟨hm.1, fun h => hm.2 (mem_union_left _ h), fun h => hm.2 (mem_union_right _ h)⟩
    have hg_inj : Function.Injective g := fun j₁ j₂ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j₁.1 j₂.1 (fun h => hne (Subtype.ext h)))
        (hgm j₁).1 (heq ▸ (hgm j₂).1)
    have ha_ng : a ∉ Finset.univ.image g := fun h => by
      obtain ⟨j, _, hj⟩ := mem_image.mp h
      exact Finset.disjoint_left.mp (hdisj i j.1 j.2.symm) haB (hj ▸ (hgm j).1)
    have hd_ng : d ∉ Finset.univ.image g := fun h => by
      obtain ⟨j, _, hj⟩ := mem_image.mp h
      exact Finset.disjoint_left.mp (hdisj i j.1 j.2.symm) hdB (hj ▸ (hgm j).1)
    refine ⟨?_, ?_, ?_, ?_, ?_, had, fun j => ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_biUnion.mpr ⟨i, mem_univ i, haB⟩
      · rcases mem_insert.mp hz' with rfl | hz''
        · exact mem_biUnion.mpr ⟨i, mem_univ i, hdB⟩
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hz''
          exact mem_biUnion.mpr ⟨j.1, mem_univ j.1, (hgm j).1⟩
    · have hg_card : (Finset.univ.image g).card = m - 1 := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_subtype_compl,
            Fintype.card_fin, Fintype.card_unique]
      rw [Finset.card_insert_of_notMem (by simp [had, ha_ng]),
          Finset.card_insert_of_notMem hd_ng, hg_card]
      have hm : 1 ≤ m := Nat.pos_of_ne_zero (fun hm0 => Fin.elim0 (hm0 ▸ i))
      omega
    · ext z; simp only [H, mem_inter, mem_insert, mem_image, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hz, hzA⟩ => hz.elim id (fun hz' => hz'.elim (fun h => (hdA (h ▸ hzA)).elim)
        (fun ⟨j, hj⟩ => ((hgm j).2.1 (hj ▸ hzA)).elim)), fun h => ⟨Or.inl h, h ▸ haA⟩⟩
    · ext z; simp only [H, mem_inter, mem_insert, mem_image, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hz, hzD⟩ => hz.elim (fun h => (haD (h ▸ hzD)).elim)
        (fun hz' => hz'.elim id (fun ⟨j, hj⟩ => ((hgm j).2.2 (hj ▸ hzD)).elim)),
        fun h => ⟨Or.inr (Or.inl h), h ▸ hdD⟩⟩
    · ext z; simp only [H, mem_inter, mem_insert, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | ⟨j, rfl⟩, hzB⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (Finset.disjoint_left.mp (hdisj j.1 i j.2) (hgm j).1 hzB).elim
      · rintro (rfl | rfl); exact ⟨Or.inl rfl, haB⟩; exact ⟨Or.inr (Or.inl rfl), hdB⟩
    · ext z; simp only [H, mem_inter, mem_insert, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | ⟨k, rfl⟩, hzB⟩
        · exact (Finset.disjoint_left.mp (hdisj i j.1 j.2.symm) haB hzB).elim
        · exact (Finset.disjoint_left.mp (hdisj i j.1 j.2.symm) hdB hzB).elim
        · by_cases hkj : k = j
          · exact congrArg g hkj
          · exact (Finset.disjoint_left.mp (hdisj k.1 j.1 (fun h => hkj (Subtype.ext h)))
              (hgm k).1 hzB).elim
      · rintro rfl; exact ⟨Or.inr (Or.inr ⟨j, rfl⟩), (hgm j).1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨i, _, hHi⟩ := mem_biUnion.mp hH
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hHi
    obtain ⟨hp1, hp23⟩ := mem_product.mp hp; obtain ⟨hp2, hp3⟩ := mem_product.mp hp23
    obtain ⟨hsub, _, hA, hD, hBi, _, hBj⟩ := hdec i p hp1 hp2 hp3
    rw [mem_minimalHittingSets_iff_private]
    refine ⟨append_hit_mk B A₀ D₀ _ (Subset.trans hsub (fun x hx => mem_union_left _ (mem_union_left _ hx)))
      (fun j => by
        by_cases hji : j = i
        · rw [hji, hBi]; exact insert_nonempty _ _
        · rw [hBj ⟨j, hji⟩]; exact singleton_nonempty _)
      (by rw [hA]; exact singleton_nonempty _) (by rw [hD]; exact singleton_nonempty _), fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl | hc'
    · exact ⟨Fin.natAdd m 0, by rw [hF_A]; exact hA⟩
    · rcases mem_insert.mp hc' with rfl | hc''
      · exact ⟨Fin.natAdd m 1, by rw [hF_D]; exact hD⟩
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hc''
        exact ⟨Fin.castAdd 2 j.1, by rw [Fin.append_left]; exact hBj j⟩
  · intro H hH
    obtain ⟨i, _, hHi⟩ := mem_biUnion.mp hH
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hHi
    obtain ⟨hp1, hp23⟩ := mem_product.mp hp; obtain ⟨hp2, hp3⟩ := mem_product.mp hp23
    obtain ⟨hsub, hcard, _⟩ := hdec i p hp1 hp2 hp3
    exact ⟨Finset.sdiff_eq_empty_iff_subset.mpr hsub, hcard⟩
  · rw [Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun H hi hj => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      obtain ⟨hp1, hp23⟩ := mem_product.mp hp; obtain ⟨hp2, hp3⟩ := mem_product.mp hp23
      obtain ⟨q, hq, hEq⟩ := mem_image.mp hj
      obtain ⟨hq1, hq23⟩ := mem_product.mp hq; obtain ⟨hq2, hq3⟩ := mem_product.mp hq23
      obtain ⟨_, _, _, _, hBi, hne, _⟩ := hdec i p hp1 hp2 hp3
      obtain ⟨_, _, _, _, _, _, hBj⟩ := hdec j q hq1 hq2 hq3
      have h1 : (insert p.1 (insert p.2.1 (Finset.univ.image p.2.2)) ∩ B i).card = 2 := by
        rw [hBi, Finset.card_pair hne]
      have h2 : (insert p.1 (insert p.2.1 (Finset.univ.image p.2.2)) ∩ B i).card = 1 := by
        rw [← hEq, hBj ⟨i, hij⟩, Finset.card_singleton]
      omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Fintype.card_piFinset,
        mul_assoc]
    · congr 1
      rw [← Finset.prod_subtype (Finset.univ.erase i) (fun j => by simp)
            (fun j => (B j \ (A₀ ∪ D₀)).card)]
    · intro p hp q hq hpq
      dsimp only at hpq
      simp only [mem_coe, mem_product] at hp hq
      obtain ⟨_, _, hpA, hpD, _, _, hpB⟩ := hdec i p hp.1 hp.2.1 hp.2.2
      obtain ⟨_, _, hqA, hqD, _, _, hqB⟩ := hdec i q hq.1 hq.2.1 hq.2.2
      refine Prod.ext (singleton_injective (hpA.symm.trans (hpq ▸ hqA)))
        (Prod.ext (singleton_injective (hpD.symm.trans (hpq ▸ hqD))) (funext fun j => ?_))
      exact singleton_injective ((hpB j).symm.trans (hpq ▸ hqB j))

private lemma six_families_weight_le {m s : ℕ} (B : Fin m → Finset α) (A₀ D₀ : Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    let U := Finset.univ.biUnion B
    let T_all := Fintype.piFinset B
    let img : (Fin m → α) → Finset α := fun f => Finset.univ.image f
    let T_11 := T_all.filter (fun f => (img f ∩ A₀).Nonempty ∧ (img f ∩ D₀).Nonempty)
    let T_10 := T_all.filter (fun f => (img f ∩ A₀).Nonempty ∧ ¬ (img f ∩ D₀).Nonempty)
    let T_01 := T_all.filter (fun f => ¬ (img f ∩ A₀).Nonempty ∧ (img f ∩ D₀).Nonempty)
    let T_00 := T_all.filter (fun f => ¬ (img f ∩ A₀).Nonempty ∧ ¬ (img f ∩ D₀).Nonempty)
    (T_11.card : ℝ) * ((s : ℝ) ^ m)⁻¹ +
    ((∑ i : Fin m, ((B i ∩ A₀) \ D₀).card * ((B i ∩ D₀) \ A₀).card *
        ∏ j ∈ Finset.univ.erase i, (B j \ (A₀ ∪ D₀)).card : ℕ) : ℝ) * ((s : ℝ) ^ (m + 1))⁻¹ +
    ((T_10.card * (D₀ \ U).card : ℕ) : ℝ) * ((s : ℝ) ^ (m + 1))⁻¹ +
    ((T_01.card * (A₀ \ U).card : ℕ) : ℝ) * ((s : ℝ) ^ (m + 1))⁻¹ +
    ((T_00.card * ((A₀ ∩ D₀) \ U).card : ℕ) : ℝ) * ((s : ℝ) ^ (m + 1))⁻¹ +
    ((T_00.card * ((A₀ \ (U ∪ D₀)).card * (D₀ \ (U ∪ A₀)).card) : ℕ) : ℝ) * ((s : ℝ) ^ (m + 2))⁻¹ ≤
      hittingWeight s (Fin.append B ![A₀, D₀]) := by
  classical
  intro U T_all img T_11 T_10 T_01 T_00
  let F := Fin.append B ![A₀, D₀]
  have hF_B : ∀ i : Fin m, F (Fin.castAdd 2 i) = B i := fun i => Fin.append_left B ![A₀, D₀] i
  have hF_A : F (Fin.natAdd m 0) = A₀ := by simp [F]
  have hF_D : F (Fin.natAdd m 1) = D₀ := by simp [F]
  let R_A := A₀ \ U; let R_D := D₀ \ U; let R_AD := (A₀ ∩ D₀) \ U
  let R_A' := A₀ \ (U ∪ D₀); let R_D' := D₀ \ (U ∪ A₀)
  have himg_mem : ∀ f ∈ T_all, ∀ i, f i ∈ B i := fun f hf i => Fintype.mem_piFinset.mp hf i
  have himg_sub : ∀ f ∈ T_all, img f ⊆ U := fun f hf x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_biUnion.mpr ⟨i, mem_univ i, himg_mem f hf i⟩
  have himg_inter_B : ∀ f ∈ T_all, ∀ i, img f ∩ B i = {f i} := fun f hf i => by
    ext x; simp only [img, mem_inter, mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hxi⟩
      by_cases hij : j = i
      · exact congrArg f hij
      · exact False.elim (Finset.disjoint_left.mp (hdisj j i hij) (himg_mem f hf j) hxi)
    · rintro rfl; exact ⟨⟨i, rfl⟩, himg_mem f hf i⟩
  have himg_inj : Set.InjOn img (T_all : Set (Fin m → α)) := fun f hf g hg hfg => by
    funext i; exact singleton_injective ((himg_inter_B f hf i).symm.trans (hfg ▸ himg_inter_B g hg i))
  have himg_card : ∀ f ∈ T_all, (img f).card = m := fun f hf => by
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i j hne) (himg_mem f hf i) (hij ▸ himg_mem f hf j)
    simpa [img] using Finset.card_image_of_injective Finset.univ hinj
  have haug1_inter_B : ∀ {f : Fin m → α} {x : α}, f ∈ T_all → x ∉ U → ∀ i,
      insert x (img f) ∩ B i = {f i} := fun {f x} hf hxU i => by
    rw [Finset.insert_inter_of_notMem (fun h => hxU (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)), himg_inter_B f hf i]
  have haug1_inj : ∀ {T : Finset (Fin m → α)} {R : Finset α}, T ⊆ T_all → Disjoint R U →
      Set.InjOn (fun p : (Fin m → α) × α => insert p.2 (img p.1)) ((T ×ˢ R : Finset _) : Set _) := by
    intro T R hT hRU p hp q hq hpq
    dsimp only at hpq; simp only [mem_coe, mem_product] at hp hq
    have hpU : p.2 ∉ U := fun h => Finset.disjoint_left.mp hRU hp.2 h
    have hqU : q.2 ∉ U := fun h => Finset.disjoint_left.mp hRU hq.2 h
    have h1 : insert p.2 (img p.1) ∩ U = img p.1 := by
      rw [Finset.insert_inter_of_notMem hpU, Finset.inter_eq_left.mpr (himg_sub p.1 (hT hp.1))]
    have h2 : insert q.2 (img q.1) ∩ U = img q.1 := by
      rw [Finset.insert_inter_of_notMem hqU, Finset.inter_eq_left.mpr (himg_sub q.1 (hT hq.1))]
    have h3 : insert p.2 (img p.1) \ U = {p.2} := by
      ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, hzU⟩ => hz.elim id (fun h => (hzU (himg_sub p.1 (hT hp.1) h)).elim),
             fun h => ⟨Or.inl h, h ▸ hpU⟩⟩
    have h4 : insert q.2 (img q.1) \ U = {q.2} := by
      ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, hzU⟩ => hz.elim id (fun h => (hzU (himg_sub q.1 (hT hq.1) h)).elim),
             fun h => ⟨Or.inl h, h ▸ hqU⟩⟩
    exact Prod.ext (himg_inj (hT hp.1) (hT hq.1) (h1.symm.trans (hpq ▸ h2)))
      (singleton_injective (h3.symm.trans (hpq ▸ h4)))
  let S_11 := T_11.image img
  let S_10 := (T_10 ×ˢ R_D).image (fun p => insert p.2 (img p.1))
  let S_01 := (T_01 ×ˢ R_A).image (fun p => insert p.2 (img p.1))
  let S_00_1 := (T_00 ×ˢ R_AD).image (fun p => insert p.2 (img p.1))
  let S_00_2 := (T_00 ×ˢ (R_A' ×ˢ R_D')).image (fun p => insert p.2.1 (insert p.2.2 (img p.1)))
  let multSet (i : Fin m) : Finset (Finset α) :=
    (((B i ∩ A₀) \ D₀) ×ˢ (((B i ∩ D₀) \ A₀) ×ˢ
      Fintype.piFinset (fun j : {j : Fin m // j ≠ i} => B j.1 \ (A₀ ∪ D₀)))).image
      (fun p => insert p.1 (insert p.2.1 (Finset.univ.image p.2.2)))
  let S_mult := Finset.univ.biUnion multSet
  obtain ⟨hSmult_sub, hSmult_fp, hSmult_card⟩ := multSet_props B A₀ D₀ hdisj
  have hS11_sub : S_11 ⊆ minimalHittingSets F := by
    intro H hH; obtain ⟨f, hf, rfl⟩ := mem_image.mp hH
    obtain ⟨hf_all, hA, hD⟩ := mem_filter.mp hf
    rw [mem_minimalHittingSets_iff_private]
    refine ⟨append_hit_mk B A₀ D₀ _ (Subset.trans (himg_sub f hf_all) (fun x hx => mem_union_left _ (mem_union_left _ hx)))
      (fun i => by rw [himg_inter_B f hf_all i]; exact singleton_nonempty _) hA hD, fun c hc => ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact ⟨Fin.castAdd 2 i, by rw [hF_B, himg_inter_B f hf_all i]⟩
  have hS10_sub : S_10 ⊆ minimalHittingSets F := by
    intro H hH; obtain ⟨⟨f, x⟩, hfx, rfl⟩ := mem_image.mp hH
    obtain ⟨hf, hx⟩ := mem_product.mp hfx; obtain ⟨hf_all, hA, hnotD⟩ := mem_filter.mp hf
    obtain ⟨hxD, hxU⟩ := mem_sdiff.mp hx
    rw [mem_minimalHittingSets_iff_private]
    refine ⟨append_hit_mk B A₀ D₀ _ (fun y hy => by
        rcases mem_insert.mp hy with rfl | hy'; · exact mem_union_right _ hxD
        · exact mem_union_left _ (mem_union_left _ (himg_sub f hf_all hy')))
      (fun i => by rw [haug1_inter_B hf_all hxU i]; exact singleton_nonempty _)
      (by obtain ⟨y, hy⟩ := hA; exact ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩⟩)
      ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hxD⟩⟩, fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl | hc'
    · refine ⟨Fin.natAdd m 1, ?_⟩
      rw [hF_D, Finset.insert_inter_of_mem hxD, Finset.not_nonempty_iff_eq_empty.mp hnotD]; rfl
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc'
      exact ⟨Fin.castAdd 2 i, by rw [hF_B, haug1_inter_B hf_all hxU i]⟩
  have hS01_sub : S_01 ⊆ minimalHittingSets F := by
    intro H hH; obtain ⟨⟨f, x⟩, hfx, rfl⟩ := mem_image.mp hH
    obtain ⟨hf, hx⟩ := mem_product.mp hfx; obtain ⟨hf_all, hnotA, hD⟩ := mem_filter.mp hf
    obtain ⟨hxA, hxU⟩ := mem_sdiff.mp hx
    rw [mem_minimalHittingSets_iff_private]
    refine ⟨append_hit_mk B A₀ D₀ _ (fun y hy => by
        rcases mem_insert.mp hy with rfl | hy'; · exact mem_union_left _ (mem_union_right _ hxA)
        · exact mem_union_left _ (mem_union_left _ (himg_sub f hf_all hy')))
      (fun i => by rw [haug1_inter_B hf_all hxU i]; exact singleton_nonempty _)
      ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hxA⟩⟩
      (by obtain ⟨y, hy⟩ := hD; exact ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩⟩),
      fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl | hc'
    · refine ⟨Fin.natAdd m 0, ?_⟩
      rw [hF_A, Finset.insert_inter_of_mem hxA, Finset.not_nonempty_iff_eq_empty.mp hnotA]; rfl
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc'
      exact ⟨Fin.castAdd 2 i, by rw [hF_B, haug1_inter_B hf_all hxU i]⟩
  have hS001_sub : S_00_1 ⊆ minimalHittingSets F := by
    intro H hH; obtain ⟨⟨f, x⟩, hfx, rfl⟩ := mem_image.mp hH
    obtain ⟨hf, hx⟩ := mem_product.mp hfx; obtain ⟨hf_all, hnotA, _⟩ := mem_filter.mp hf
    obtain ⟨hxAD, hxU⟩ := mem_sdiff.mp hx; obtain ⟨hxA, hxD⟩ := mem_inter.mp hxAD
    rw [mem_minimalHittingSets_iff_private]
    refine ⟨append_hit_mk B A₀ D₀ _ (fun y hy => by
        rcases mem_insert.mp hy with rfl | hy'; · exact mem_union_left _ (mem_union_right _ hxA)
        · exact mem_union_left _ (mem_union_left _ (himg_sub f hf_all hy')))
      (fun i => by rw [haug1_inter_B hf_all hxU i]; exact singleton_nonempty _)
      ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hxA⟩⟩
      ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hxD⟩⟩, fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl | hc'
    · refine ⟨Fin.natAdd m 0, ?_⟩
      rw [hF_A, Finset.insert_inter_of_mem hxA, Finset.not_nonempty_iff_eq_empty.mp hnotA]; rfl
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hc'
      exact ⟨Fin.castAdd 2 i, by rw [hF_B, haug1_inter_B hf_all hxU i]⟩
  have hS002_sub : S_00_2 ⊆ minimalHittingSets F := by
    intro H hH; obtain ⟨⟨f, x, y⟩, hfxy, rfl⟩ := mem_image.mp hH
    obtain ⟨hf, hxy⟩ := mem_product.mp hfxy; obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨hf_all, hnotA, hnotD⟩ := mem_filter.mp hf
    obtain ⟨hxA, hxUD⟩ := mem_sdiff.mp hx; obtain ⟨hyD, hyUA⟩ := mem_sdiff.mp hy
    have hxU : x ∉ U := fun h => hxUD (mem_union_left _ h)
    have hxD : x ∉ D₀ := fun h => hxUD (mem_union_right _ h)
    have hyU : y ∉ U := fun h => hyUA (mem_union_left _ h)
    have hyA : y ∉ A₀ := fun h => hyUA (mem_union_right _ h)
    have hB_int : ∀ i, insert x (insert y (img f)) ∩ B i = {f i} := fun i => by
      rw [Finset.insert_inter_of_notMem (fun h => hxU (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)),
          haug1_inter_B hf_all hyU i]
    rw [mem_minimalHittingSets_iff_private]
    refine ⟨append_hit_mk B A₀ D₀ _ (fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'; · exact mem_union_left _ (mem_union_right _ hxA)
        · rcases mem_insert.mp hz' with rfl | hz''; · exact mem_union_right _ hyD
          · exact mem_union_left _ (mem_union_left _ (himg_sub f hf_all hz'')))
      (fun i => by rw [hB_int i]; exact singleton_nonempty _)
      ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hxA⟩⟩
      ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hyD⟩⟩, fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl | hc'
    · refine ⟨Fin.natAdd m 0, ?_⟩
      rw [hF_A, Finset.insert_inter_of_mem hxA, Finset.insert_inter_of_notMem hyA,
          Finset.not_nonempty_iff_eq_empty.mp hnotA]; rfl
    · rcases mem_insert.mp hc' with rfl | hc''
      · refine ⟨Fin.natAdd m 1, ?_⟩
        rw [hF_D, Finset.insert_inter_of_notMem hxD, Finset.insert_inter_of_mem hyD,
            Finset.not_nonempty_iff_eq_empty.mp hnotD]; rfl
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hc''
        exact ⟨Fin.castAdd 2 i, by rw [hF_B, hB_int i]⟩
  have hS11_fp : ∀ H ∈ S_11, H \ U = ∅ ∧ H.card = m := fun H hH => by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hH; have hf_all := (mem_filter.mp hf).1
    exact ⟨Finset.sdiff_eq_empty_iff_subset.mpr (himg_sub f hf_all), himg_card f hf_all⟩
  have haug1_fp : ∀ {f : Fin m → α} {x : α}, f ∈ T_all → x ∉ U →
      (insert x (img f) \ U).card = 1 ∧ (insert x (img f)).card = m + 1 ∧
      insert x (img f) ∩ U = img f := fun {f x} hf hxU => by
    have hsd : insert x (img f) \ U = {x} := by
      ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, hzU⟩ => hz.elim id (fun h => (hzU (himg_sub f hf h)).elim),
             fun h => ⟨Or.inl h, h ▸ hxU⟩⟩
    exact ⟨by rw [hsd, Finset.card_singleton],
      by rw [Finset.card_insert_of_notMem (fun h => hxU (himg_sub f hf h)), himg_card f hf],
      by rw [Finset.insert_inter_of_notMem hxU, Finset.inter_eq_left.mpr (himg_sub f hf)]⟩
  have hS10_fp : ∀ H ∈ S_10, (H \ U).card = 1 ∧ H.card = m + 1 ∧
      (H ∩ U ∩ A₀).Nonempty ∧ ¬ (H ∩ U ∩ D₀).Nonempty := fun H hH => by
    obtain ⟨⟨f, x⟩, hfx, rfl⟩ := mem_image.mp hH
    obtain ⟨hf, hx⟩ := mem_product.mp hfx; obtain ⟨hf_all, hA, hnotD⟩ := mem_filter.mp hf
    obtain ⟨h1, h2, hHU⟩ := haug1_fp hf_all (mem_sdiff.mp hx).2
    exact ⟨h1, h2, by rw [hHU]; exact hA, by rw [hHU]; exact hnotD⟩
  have hS01_fp : ∀ H ∈ S_01, (H \ U).card = 1 ∧ H.card = m + 1 ∧
      ¬ (H ∩ U ∩ A₀).Nonempty ∧ (H ∩ U ∩ D₀).Nonempty := fun H hH => by
    obtain ⟨⟨f, x⟩, hfx, rfl⟩ := mem_image.mp hH
    obtain ⟨hf, hx⟩ := mem_product.mp hfx; obtain ⟨hf_all, hnotA, hD⟩ := mem_filter.mp hf
    obtain ⟨h1, h2, hHU⟩ := haug1_fp hf_all (mem_sdiff.mp hx).2
    exact ⟨h1, h2, by rw [hHU]; exact hnotA, by rw [hHU]; exact hD⟩
  have hS001_fp : ∀ H ∈ S_00_1, (H \ U).card = 1 ∧ H.card = m + 1 ∧
      ¬ (H ∩ U ∩ A₀).Nonempty ∧ ¬ (H ∩ U ∩ D₀).Nonempty := fun H hH => by
    obtain ⟨⟨f, x⟩, hfx, rfl⟩ := mem_image.mp hH
    obtain ⟨hf, hx⟩ := mem_product.mp hfx; obtain ⟨hf_all, hnotA, hnotD⟩ := mem_filter.mp hf
    obtain ⟨h1, h2, hHU⟩ := haug1_fp hf_all (mem_sdiff.mp hx).2
    exact ⟨h1, h2, by rw [hHU]; exact hnotA, by rw [hHU]; exact hnotD⟩
  have hS002_fp : ∀ H ∈ S_00_2, (H \ U).card = 2 ∧ H.card = m + 2 := fun H hH => by
    obtain ⟨⟨f, x, y⟩, hfxy, rfl⟩ := mem_image.mp hH
    obtain ⟨hf, hxy⟩ := mem_product.mp hfxy; obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hf_all := (mem_filter.mp hf).1
    have hxU : x ∉ U := fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)
    have hyU : y ∉ U := fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)
    have hxy_ne : x ≠ y := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ (h ▸ (mem_sdiff.mp hy).1))
    have hx_img : x ∉ img f := fun h => hxU (himg_sub f hf_all h)
    have hsd : insert x (insert y (img f)) \ U = {x, y} := by
      ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hz, hzU⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hzU (himg_sub f hf_all hz)).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hxU⟩
        · exact ⟨Or.inr (Or.inl rfl), hyU⟩
    exact ⟨by rw [hsd, Finset.card_pair hxy_ne],
      by rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hx_img]),
             Finset.card_insert_of_notMem (fun h => hyU (himg_sub f hf_all h)), himg_card f hf_all]⟩
  have hS002_card : S_00_2.card = T_00.card * (R_A'.card * R_D'.card) := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product]
    intro p hp q hq hpq
    dsimp only at hpq; simp only [mem_coe, mem_product] at hp hq
    have hf1 := (mem_filter.mp hp.1).1; have hf2 := (mem_filter.mp hq.1).1
    have hdec2 : ∀ r : (Fin m → α) × α × α, r.1 ∈ T_all → r.2.1 ∈ R_A' → r.2.2 ∈ R_D' →
        insert r.2.1 (insert r.2.2 (img r.1)) ∩ U = img r.1 ∧
        (insert r.2.1 (insert r.2.2 (img r.1)) \ U) ∩ A₀ = {r.2.1} ∧
        (insert r.2.1 (insert r.2.2 (img r.1)) \ U) ∩ D₀ = {r.2.2} := by
      intro r hr1 hr2 hr3
      have hxU : r.2.1 ∉ U := fun h => (mem_sdiff.mp hr2).2 (mem_union_left _ h)
      have hyU : r.2.2 ∉ U := fun h => (mem_sdiff.mp hr3).2 (mem_union_left _ h)
      refine ⟨by rw [Finset.insert_inter_of_notMem hxU, Finset.insert_inter_of_notMem hyU,
          Finset.inter_eq_left.mpr (himg_sub r.1 hr1)], ?_, ?_⟩
      · ext z; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨rfl | rfl | hz, hzU⟩, hzA⟩
          · rfl
          · exact ((mem_sdiff.mp hr3).2 (mem_union_right _ hzA)).elim
          · exact (hzU (himg_sub r.1 hr1 hz)).elim
        · rintro rfl; exact ⟨⟨Or.inl rfl, hxU⟩, (mem_sdiff.mp hr2).1⟩
      · ext z; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨rfl | rfl | hz, hzU⟩, hzD⟩
          · exact ((mem_sdiff.mp hr2).2 (mem_union_right _ hzD)).elim
          · rfl
          · exact (hzU (himg_sub r.1 hr1 hz)).elim
        · rintro rfl; exact ⟨⟨Or.inr (Or.inl rfl), hyU⟩, (mem_sdiff.mp hr3).1⟩
    obtain ⟨hU1, hA1, hD1⟩ := hdec2 p hf1 hp.2.1 hp.2.2
    obtain ⟨hU2, hA2, hD2⟩ := hdec2 q hf2 hq.2.1 hq.2.2
    exact Prod.ext (himg_inj hf1 hf2 (hU1.symm.trans (hpq ▸ hU2)))
      (Prod.ext (singleton_injective (hA1.symm.trans (hpq ▸ hA2)))
        (singleton_injective (hD1.symm.trans (hpq ▸ hD2))))
  have hd_11_m : Disjoint S_11 S_mult := Finset.disjoint_left.mpr fun H h1 h2 => by
    have := (hS11_fp H h1).2; have := (hSmult_fp H h2).2; omega
  have hd_10_01 : Disjoint S_10 S_01 := Finset.disjoint_left.mpr fun H h1 h2 =>
    (hS01_fp H h2).2.2.1 (hS10_fp H h1).2.2.1
  have hd_1001_001 : Disjoint (S_10 ∪ S_01) S_00_1 := Finset.disjoint_left.mpr fun H h1 h2 => by
    rcases mem_union.mp h1 with h | h
    · exact (hS001_fp H h2).2.2.1 (hS10_fp H h).2.2.1
    · exact (hS001_fp H h2).2.2.2 (hS01_fp H h).2.2.2
  have hG0_sd : ∀ H ∈ S_11 ∪ S_mult, (H \ U).card = 0 := fun H hH => by
    rcases mem_union.mp hH with h | h
    · rw [(hS11_fp H h).1]; rfl
    · rw [show H \ U = ∅ from (hSmult_fp H h).1]; rfl
  have hG1_sd : ∀ H ∈ S_10 ∪ S_01 ∪ S_00_1, (H \ U).card = 1 := fun H hH => by
    rcases mem_union.mp hH with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact (hS10_fp H h1).1
      · exact (hS01_fp H h2).1
    · exact (hS001_fp H h3).1
  have hd_G0_G1 : Disjoint (S_11 ∪ S_mult) (S_10 ∪ S_01 ∪ S_00_1) :=
    Finset.disjoint_left.mpr fun H h0 h1 => by have := hG0_sd H h0; have := hG1_sd H h1; omega
  have hd_G01_2 : Disjoint ((S_11 ∪ S_mult) ∪ (S_10 ∪ S_01 ∪ S_00_1)) S_00_2 :=
    Finset.disjoint_left.mpr fun H h01 h2 => by
      have h2c := (hS002_fp H h2).1
      rcases mem_union.mp h01 with h0 | h1
      · have := hG0_sd H h0; omega
      · have := hG1_sd H h1; omega
  have hsub_all : (S_11 ∪ S_mult) ∪ (S_10 ∪ S_01 ∪ S_00_1) ∪ S_00_2 ⊆ minimalHittingSets F :=
    union_subset (union_subset (union_subset hS11_sub hSmult_sub)
      (union_subset (union_subset hS10_sub hS01_sub) hS001_sub)) hS002_sub
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun H => ((s : ℝ) ^ H.card)⁻¹) hsub_all
    (fun H _ _ => by positivity)
  rw [Finset.sum_union hd_G01_2, Finset.sum_union hd_G0_G1, Finset.sum_union hd_11_m,
      Finset.sum_union hd_1001_001, Finset.sum_union hd_10_01] at hle
  rw [sum_const_card_weight (fun H hH => (hS11_fp H hH).2),
      sum_const_card_weight (fun H hH => (hSmult_fp H hH).2),
      sum_const_card_weight (fun H hH => (hS10_fp H hH).2.1),
      sum_const_card_weight (fun H hH => (hS01_fp H hH).2.1),
      sum_const_card_weight (fun H hH => (hS001_fp H hH).2.1),
      sum_const_card_weight (fun H hH => (hS002_fp H hH).2)] at hle
  have hS11_card : S_11.card = T_11.card := Finset.card_image_of_injOn
    (himg_inj.mono (fun f hf => (mem_filter.mp hf).1))
  have hS10_card : S_10.card = T_10.card * R_D.card := by
    rw [Finset.card_image_of_injOn (haug1_inj (fun f hf => (mem_filter.mp hf).1)
          (Finset.disjoint_left.mpr fun x hx hU => (mem_sdiff.mp hx).2 hU)), Finset.card_product]
  have hS01_card : S_01.card = T_01.card * R_A.card := by
    rw [Finset.card_image_of_injOn (haug1_inj (fun f hf => (mem_filter.mp hf).1)
          (Finset.disjoint_left.mpr fun x hx hU => (mem_sdiff.mp hx).2 hU)), Finset.card_product]
  have hS001_card : S_00_1.card = T_00.card * R_AD.card := by
    rw [Finset.card_image_of_injOn (haug1_inj (fun f hf => (mem_filter.mp hf).1)
          (Finset.disjoint_left.mpr fun x hx hU => (mem_sdiff.mp hx).2 hU)), Finset.card_product]
  rw [hS11_card, hSmult_card, hS10_card, hS01_card, hS001_card, hS002_card] at hle
  unfold hittingWeight; linarith

private lemma classa_finish {a b μ W : ℝ} (L : List BlockData)
    (hA : listA L = a) (hB : listB L = b)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hμ0 : 0 ≤ μ)
    (hP0_le1 : listP0 L ≤ 1)
    (hW : 1 - a * listPA L - b * listPD L +
        (a + b - 1 + μ + (1 - a - μ) * (1 - b - μ)) * listP0 L + listE L ≤ W) :
    pConst ^ 2 ≤ W := by
  set c₀ := a + b - 1 + μ + (1 - a - μ) * (1 - b - μ)
  set c := a * b - (max (1 - (a + b)) 0) ^ 2 / 4
  have hc_le_c₀ : c ≤ c₀ := by
    have hid : c₀ = a * b + μ * (a + b - 1) + μ ^ 2 := by simp only [c₀]; ring
    rw [hid]
    by_cases hu : 1 ≤ a + b
    · have hmax : max (1 - (a + b)) 0 = 0 := max_eq_right (by linarith only [hu])
      simp only [c, hmax]
      nlinarith only [hμ0, hu, sq_nonneg μ]
    · push Not at hu
      have hmax : max (1 - (a + b)) 0 = 1 - (a + b) := max_eq_left (by linarith only [hu])
      simp only [c, hmax]
      nlinarith only [sq_nonneg (μ - (1 - (a + b)) / 2)]
  have hW_c : 1 - a * listPA L - b * listPD L + c * listP0 L + listE L ≤ W := by
    have hmul := mul_le_mul_of_nonneg_right hc_le_c₀ (listP0_nonneg L)
    linarith only [hW, hmul]
  by_cases hc_pos : 0 < c
  · have hc1 : c ≤ 1 := by
      have hsq : 0 ≤ (max (1 - (a + b)) 0) ^ 2 / 4 := by positivity
      nlinarith only [ha0, ha1, hb0, hb1, hsq, show c = a * b - (max (1 - (a + b)) 0) ^ 2 / 4 from rfl]
    have hw_le : wTilde a b c L ≤ 1 - a * listPA L - b * listPD L + c * listP0 L + listE L := by
      unfold wTilde
      have hE0 : 0 ≤ listE L := listE_nonneg L
      nlinarith only [hc1, hE0]
    exact le_trans (wTilde_ge_p_sq ha0 ha1 hb0 hb1 hc_pos rfl L hA hB) (le_trans hw_le hW_c)
  · push Not at hc_pos
    exact le_trans (classa_bound_of_c_nonpos ha0 ha1 hb0 hb1 rfl hc_pos
      (hA ▸ listPA_le_exp_neg L) (hB ▸ listPD_le_exp_neg L) hP0_le1 (listE_nonneg L)) hW_c

/-- **Combinatorial lower bound (`eq:classa`):** Weight of two `s`-sets `A₀, D₀` over pairwise
    disjoint `s`-sets `B_1, ..., B_m` is at least `p²`. -/
theorem two_centers_over_disjoint_weight_ge_p_sq {m s : ℕ} (hs : 1 ≤ s)
    (B : Fin m → Finset α) (A₀ D₀ : Finset α)
    (hB : ∀ i, (B i).card = s) (hA₀ : A₀.card = s) (hD₀ : D₀.card = s)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    pConst ^ 2 ≤ hittingWeight s (Fin.append B ![A₀, D₀]) := by
  classical
  let U := Finset.univ.biUnion B
  let R_A := A₀ \ U; let R_D := D₀ \ U; let R_AD := (A₀ ∩ D₀) \ U
  let R_A' := A₀ \ (U ∪ D₀); let R_D' := D₀ \ (U ∪ A₀)
  let T_all := Fintype.piFinset B
  let img : (Fin m → α) → Finset α := fun f => Finset.univ.image f
  let T_11 := T_all.filter (fun f => (img f ∩ A₀).Nonempty ∧ (img f ∩ D₀).Nonempty)
  let T_10 := T_all.filter (fun f => (img f ∩ A₀).Nonempty ∧ ¬ (img f ∩ D₀).Nonempty)
  let T_01 := T_all.filter (fun f => ¬ (img f ∩ A₀).Nonempty ∧ (img f ∩ D₀).Nonempty)
  let T_00 := T_all.filter (fun f => ¬ (img f ∩ A₀).Nonempty ∧ ¬ (img f ∩ D₀).Nonempty)
  have hW_ge_6 := six_families_weight_le (s := s) B A₀ D₀ hdisj
  let fB : Fin m → BlockData := blockOf hs B A₀ D₀ hB
  let L : List BlockData := (List.finRange m).map fB
  set a := listA L; set b := listB L
  set PA := listPA L; set PD := listPD L; set P0 := listP0 L; set E := listE L
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hsm_ne : ((s : ℝ) ^ m) ≠ 0 := by positivity
  have ha_eq : a = ((A₀ ∩ U).card : ℝ) / (s : ℝ) := by
    have hdisj_A : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i => B i ∩ A₀) :=
      fun i _ j _ hij => (hdisj i j hij).mono inter_subset_left inter_subset_left
    have hun : A₀ ∩ U = Finset.univ.biUnion (fun i => B i ∩ A₀) := by
      ext x; simp only [U, mem_inter, mem_biUnion, mem_univ, true_and]; tauto
    have hcard : (A₀ ∩ U).card = ∑ i : Fin m, (B i ∩ A₀).card := by rw [hun, Finset.card_biUnion hdisj_A]
    simp only [a, L, listA, List.map_map, Function.comp_def, list_finRange_sum, fB, blockOf_x,
      div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hcard]
  have hb_eq : b = ((D₀ ∩ U).card : ℝ) / (s : ℝ) := by
    have hdisj_D : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i => B i ∩ D₀) :=
      fun i _ j _ hij => (hdisj i j hij).mono inter_subset_left inter_subset_left
    have hun : D₀ ∩ U = Finset.univ.biUnion (fun i => B i ∩ D₀) := by
      ext x; simp only [U, mem_inter, mem_biUnion, mem_univ, true_and]; tauto
    have hcard : (D₀ ∩ U).card = ∑ i : Fin m, (B i ∩ D₀).card := by rw [hun, Finset.card_biUnion hdisj_D]
    simp only [b, L, listB, List.map_map, Function.comp_def, list_finRange_sum, fB, blockOf_y,
      div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hcard]
  have hRA_ratio : (R_A.card : ℝ) / (s : ℝ) = 1 - a := by
    rw [ha_eq]
    have hc : ((A₀ \ U).card : ℝ) + ((A₀ ∩ U).card : ℝ) = (s : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_inter A₀ U).trans hA₀
    field_simp [hs_ne]; linarith
  have hRD_ratio : (R_D.card : ℝ) / (s : ℝ) = 1 - b := by
    rw [hb_eq]
    have hc : ((D₀ \ U).card : ℝ) + ((D₀ ∩ U).card : ℝ) = (s : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_inter D₀ U).trans hD₀
    field_simp [hs_ne]; linarith
  have ha0 : 0 ≤ a := listA_nonneg L
  have hb0 : 0 ≤ b := listB_nonneg L
  have ha1 : a ≤ 1 := by
    have hnn : 0 ≤ (R_A.card : ℝ) / (s : ℝ) := by positivity
    linarith [hnn, hRA_ratio]
  have hb1 : b ≤ 1 := by
    have hnn : 0 ≤ (R_D.card : ℝ) / (s : ℝ) := by positivity
    linarith [hnn, hRD_ratio]
  set μ : ℝ := (R_AD.card : ℝ) / (s : ℝ)
  have hμ0 : 0 ≤ μ := by positivity
  have hRA'_ratio : (R_A'.card : ℝ) / (s : ℝ) = 1 - a - μ := by
    have hun : R_A' ∪ R_AD = R_A := by ext x; simp only [R_A', R_AD, R_A, mem_union, mem_sdiff, mem_inter]; tauto
    have hd : Disjoint R_A' R_AD := Finset.disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp h1).2 (mem_union_right _ (mem_inter.mp (mem_sdiff.mp h2).1).2)
    have hc : (R_A'.card : ℝ) + (R_AD.card : ℝ) = (R_A.card : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hun)
    simp only [μ]; rw [← hRA_ratio]; field_simp [hs_ne]; linarith
  have hRD'_ratio : (R_D'.card : ℝ) / (s : ℝ) = 1 - b - μ := by
    have hun : R_D' ∪ R_AD = R_D := by ext x; simp only [R_D', R_AD, R_D, mem_union, mem_sdiff, mem_inter]; tauto
    have hd : Disjoint R_D' R_AD := Finset.disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp h1).2 (mem_union_right _ (mem_inter.mp (mem_sdiff.mp h2).1).1)
    have hc : (R_D'.card : ℝ) + (R_AD.card : ℝ) = (R_D.card : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hun)
    simp only [μ]; rw [← hRD_ratio]; field_simp [hs_ne]; linarith
  have hT_all_card : (T_all.card : ℝ) = (s : ℝ) ^ m := by
    exact_mod_cast (show T_all.card = s ^ m by simp [T_all, Fintype.card_piFinset, hB])
  have hfilter_pi : ∀ S : Finset α,
      T_all.filter (fun f => ¬ (img f ∩ S).Nonempty) = Fintype.piFinset (fun i => B i \ S) := fun S => by
    ext f; simp only [T_all, mem_filter, Fintype.mem_piFinset, mem_sdiff, Finset.not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨hf, hem⟩ i; refine ⟨hf i, fun hS => ?_⟩
      exact Finset.notMem_empty (f i) (hem ▸ mem_inter.mpr ⟨mem_image.mpr ⟨i, mem_univ i, rfl⟩, hS⟩)
    · intro hf; refine ⟨fun i => (hf i).1, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := mem_inter.mp hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx1; exact (hf i).2 hx2
  have hT_00_eq : T_00 = Fintype.piFinset (fun i => B i \ (A₀ ∪ D₀)) := by
    rw [← hfilter_pi (A₀ ∪ D₀)]
    ext f; simp only [T_00, mem_filter, Finset.not_nonempty_iff_eq_empty]
    constructor
    · rintro ⟨hf, hA, hD⟩; refine ⟨hf, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
      rcases mem_union.mp hx2 with h | h
      · exact Finset.notMem_empty x (hA ▸ mem_inter.mpr ⟨hx1, h⟩)
      · exact Finset.notMem_empty x (hD ▸ mem_inter.mpr ⟨hx1, h⟩)
    · rintro ⟨hf, hAD⟩; refine ⟨hf, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_,
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
      · exact Finset.notMem_empty x (hAD ▸ mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩)
      · exact Finset.notMem_empty x (hAD ▸ mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_right _ (mem_inter.mp hx).2⟩)
  have hPA_eq : PA = ((T_all.filter (fun f => ¬ (img f ∩ A₀).Nonempty)).card : ℝ) / (s : ℝ) ^ m := by
    rw [hfilter_pi, Fintype.card_piFinset]
    simp only [PA, L, listPA, List.map_map, Function.comp_def, list_finRange_prod, fB, blockOf_one_sub_x,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_prod]
  have hPD_eq : PD = ((T_all.filter (fun f => ¬ (img f ∩ D₀).Nonempty)).card : ℝ) / (s : ℝ) ^ m := by
    rw [hfilter_pi, Fintype.card_piFinset]
    simp only [PD, L, listPD, List.map_map, Function.comp_def, list_finRange_prod, fB, blockOf_one_sub_y,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_prod]
  have hP0_eq : P0 = (T_00.card : ℝ) / (s : ℝ) ^ m := by
    rw [hT_00_eq, Fintype.card_piFinset]
    simp only [P0, L, listP0, List.map_map, Function.comp_def, list_finRange_prod, fB, blockOf,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_prod]
  have hE_eq : E = ((∑ i : Fin m, ((B i ∩ A₀) \ D₀).card * ((B i ∩ D₀) \ A₀).card *
      ∏ j ∈ Finset.univ.erase i, (B j \ (A₀ ∪ D₀)).card : ℕ) : ℝ) * ((s : ℝ) ^ (m + 1))⁻¹ := by
    rw [Nat.cast_sum, Finset.sum_mul]; simp only [E, L, listE_finRange, fB, blockOf]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod_div : ∏ j ∈ Finset.univ.erase i, ((B j \ (A₀ ∪ D₀)).card : ℝ) / (s : ℝ) =
        (∏ j ∈ Finset.univ.erase i, ((B j \ (A₀ ∪ D₀)).card : ℝ)) / (s : ℝ) ^ (m - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i),
          Finset.card_univ, Fintype.card_fin]
    rw [hprod_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
    have hm1 : m + 1 = 2 + (m - 1) := by
      have hm : 1 ≤ m := Nat.pos_of_ne_zero (fun hm0 => Fin.elim0 (hm0 ▸ i)); omega
    rw [show (s : ℝ) ^ (m + 1) = (s : ℝ) ^ 2 * (s : ℝ) ^ (m - 1) by rw [hm1, pow_add]]
    simp only [div_eq_mul_inv, mul_inv, sq]; ring
  have hT01_sum : (T_01.card : ℝ) + (T_00.card : ℝ) =
      ((T_all.filter (fun f => ¬ (img f ∩ A₀).Nonempty)).card : ℝ) := by
    have hun : T_01 ∪ T_00 = T_all.filter (fun f => ¬ (img f ∩ A₀).Nonempty) := by
      ext f; simp only [T_01, T_00, mem_union, mem_filter]; tauto
    have hd : Disjoint T_01 T_00 := Finset.disjoint_left.mpr fun f h1 h2 =>
      (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    exact_mod_cast (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hun)
  have hT10_sum : (T_10.card : ℝ) + (T_00.card : ℝ) =
      ((T_all.filter (fun f => ¬ (img f ∩ D₀).Nonempty)).card : ℝ) := by
    have hun : T_10 ∪ T_00 = T_all.filter (fun f => ¬ (img f ∩ D₀).Nonempty) := by
      ext f; simp only [T_10, T_00, mem_union, mem_filter]; tauto
    have hd : Disjoint T_10 T_00 := Finset.disjoint_left.mpr fun f h1 h2 =>
      (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    exact_mod_cast (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hun)
  have hT_all_sum : (T_11.card : ℝ) + (T_10.card : ℝ) + (T_01.card : ℝ) + (T_00.card : ℝ) =
      (T_all.card : ℝ) := by
    have hun : (T_11 ∪ T_10) ∪ (T_01 ∪ T_00) = T_all := by
      ext f; simp only [T_11, T_10, T_01, T_00, mem_union, mem_filter]; tauto
    have hd1 : Disjoint T_11 T_10 := Finset.disjoint_left.mpr fun f h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    have hd2 : Disjoint T_01 T_00 := Finset.disjoint_left.mpr fun f h1 h2 => (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
    have hd3 : Disjoint (T_11 ∪ T_10) (T_01 ∪ T_00) := Finset.disjoint_left.mpr fun f h1 h2 => by
      have hA1 : (img f ∩ A₀).Nonempty := (mem_union.mp h1).elim (fun h => (mem_filter.mp h).2.1) (fun h => (mem_filter.mp h).2.1)
      exact (mem_union.mp h2).elim (fun h => (mem_filter.mp h).2.1 hA1) (fun h => (mem_filter.mp h).2.1 hA1)
    have hc : T_11.card + T_10.card + (T_01.card + T_00.card) = T_all.card := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
          ← Finset.card_union_of_disjoint hd3, hun]
    have hcR : (T_11.card : ℝ) + (T_10.card : ℝ) + ((T_01.card : ℝ) + (T_00.card : ℝ)) = (T_all.card : ℝ) := by
      exact_mod_cast hc
    linarith
  have hW_classa : 1 - a * PA - b * PD +
      (a + b - 1 + μ + (1 - a - μ) * (1 - b - μ)) * P0 + E ≤
      hittingWeight s (Fin.append B ![A₀, D₀]) := by
    rw [← hE_eq] at hW_ge_6
    have hr10 : (T_10.card : ℝ) / (s : ℝ) ^ m = PD - P0 := by
      rw [hPD_eq, hP0_eq, ← sub_div, eq_sub_iff_add_eq.mpr hT10_sum]
    have hr01 : (T_01.card : ℝ) / (s : ℝ) ^ m = PA - P0 := by
      rw [hPA_eq, hP0_eq, ← sub_div, eq_sub_iff_add_eq.mpr hT01_sum]
    have hr11 : (T_11.card : ℝ) / (s : ℝ) ^ m = 1 - PA - PD + P0 := by
      rw [hPA_eq, hPD_eq, hP0_eq, ← hT01_sum, ← hT10_sum]
      have h1 : (T_11.card : ℝ) = (s : ℝ) ^ m - ((T_01.card : ℝ) + (T_00.card : ℝ)) -
          ((T_10.card : ℝ) + (T_00.card : ℝ)) + (T_00.card : ℝ) := by
        linarith only [hT_all_sum, hT_all_card]
      rw [h1, add_div, sub_div, sub_div, div_self hsm_ne]
    have hw_eq : (T_11.card : ℝ) * ((s : ℝ) ^ m)⁻¹ + E +
        ((T_10.card * R_D.card : ℕ) : ℝ) * ((s : ℝ) ^ (m + 1))⁻¹ +
        ((T_01.card * R_A.card : ℕ) : ℝ) * ((s : ℝ) ^ (m + 1))⁻¹ +
        ((T_00.card * R_AD.card : ℕ) : ℝ) * ((s : ℝ) ^ (m + 1))⁻¹ +
        ((T_00.card * (R_A'.card * R_D'.card) : ℕ) : ℝ) * ((s : ℝ) ^ (m + 2))⁻¹ =
        1 - a * PA - b * PD + (a + b - 1 + μ + (1 - a - μ) * (1 - b - μ)) * P0 + E := by
      push_cast
      have hp1 : ((s : ℝ) ^ (m + 1))⁻¹ = ((s : ℝ) ^ m)⁻¹ * (s : ℝ)⁻¹ := by rw [pow_succ, mul_inv]
      have hp2 : ((s : ℝ) ^ (m + 2))⁻¹ = ((s : ℝ) ^ m)⁻¹ * (s : ℝ)⁻¹ * (s : ℝ)⁻¹ := by
        rw [show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ, mul_inv, mul_inv]
      rw [hp1, hp2]
      have h1 : (T_11.card : ℝ) * ((s : ℝ) ^ m)⁻¹ = 1 - PA - PD + P0 := by simpa [div_eq_mul_inv] using hr11
      have h2 : (T_10.card : ℝ) * (R_D.card : ℝ) * (((s : ℝ) ^ m)⁻¹ * (s : ℝ)⁻¹) = (PD - P0) * (1 - b) := by
        calc _ = ((T_10.card : ℝ) / (s : ℝ) ^ m) * ((R_D.card : ℝ) / (s : ℝ)) := by simp only [div_eq_mul_inv]; ring
          _ = (PD - P0) * (1 - b) := by rw [hr10, hRD_ratio]
      have h3 : (T_01.card : ℝ) * (R_A.card : ℝ) * (((s : ℝ) ^ m)⁻¹ * (s : ℝ)⁻¹) = (PA - P0) * (1 - a) := by
        calc _ = ((T_01.card : ℝ) / (s : ℝ) ^ m) * ((R_A.card : ℝ) / (s : ℝ)) := by simp only [div_eq_mul_inv]; ring
          _ = (PA - P0) * (1 - a) := by rw [hr01, hRA_ratio]
      have h4 : (T_00.card : ℝ) * (R_AD.card : ℝ) * (((s : ℝ) ^ m)⁻¹ * (s : ℝ)⁻¹) = P0 * μ := by
        calc _ = ((T_00.card : ℝ) / (s : ℝ) ^ m) * μ := by simp only [μ, div_eq_mul_inv]; ring
          _ = P0 * μ := by rw [hP0_eq]
      have h5 : (T_00.card : ℝ) * ((R_A'.card : ℝ) * (R_D'.card : ℝ)) *
          (((s : ℝ) ^ m)⁻¹ * (s : ℝ)⁻¹ * (s : ℝ)⁻¹) = P0 * (1 - a - μ) * (1 - b - μ) := by
        calc _ = ((T_00.card : ℝ) / (s : ℝ) ^ m) * ((R_A'.card : ℝ) / (s : ℝ)) * ((R_D'.card : ℝ) / (s : ℝ)) := by
              simp only [div_eq_mul_inv]; ring
          _ = P0 * (1 - a - μ) * (1 - b - μ) := by rw [hP0_eq, hRA'_ratio, hRD'_ratio]
      rw [h1, h2, h3, h4, h5]; ring
    linarith only [hW_ge_6, hw_eq]
  have hP0_le1 : P0 ≤ 1 := by
    have hT00_le : (T_00.card : ℝ) ≤ (T_all.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [hP0_eq]; exact (div_le_one (by positivity)).mpr (hT_all_card ▸ hT00_le)
  exact classa_finish L rfl rfl ha0 ha1 hb0 hb1 hμ0 hP0_le1 hW_classa

/-- **Headline Type `C` theorem (`Theorem 7.7`):** Every `s`-uniform family (`s ≥ 1`) whose
    intersection graph has a vertex cover of size at most `2` satisfies `p² ≤ W_s(A)`. -/
theorem typeC_weight_ge_p_sq {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (hU : IsUniform s A) (hcov : HasVertexCoverLeTwo (intersectionGraph A)) :
    pConst ^ 2 ≤ hittingWeight s A := by
  obtain ⟨a, b, hab⟩ := hcov
  by_cases heq : a = b
  · subst heq
    have hp := star_weight_ge_p hs A hU a (fun i j hadj => by
      rcases hab i j hadj with h | h | h | h <;> simp [h])
    have hsq : pConst ^ 2 ≤ pConst := by nlinarith [pConst_pos, pConst_lt_one]
    exact le_trans hsq hp
  · let S : Finset (Fin r) := Finset.univ \ ({a, b} : Finset (Fin r))
    let m : ℕ := S.card
    let eS : Fin m ≃ { x : Fin r // x ∈ S } := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let e2 : Fin 2 ≃ ({a, b} : Finset (Fin r)) :=
      { toFun := fun j => if j = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
        invFun := fun x => if x.1 = a then 0 else 1
        left_inv := fun j => by fin_cases j <;> simp [Ne.symm heq]
        right_inv := fun ⟨x, hx⟩ => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [Ne.symm heq] }
    let eSum : Fin (m + 2) ≃ { x : Fin r // x ∈ S } ⊕ ({a, b} : Finset (Fin r)) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr eS e2)
    let ePart : { x : Fin r // x ∈ S } ⊕ ({a, b} : Finset (Fin r)) ≃ Fin r :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x => if hx : x ∈ S then Sum.inl ⟨x, hx⟩
          else Sum.inr ⟨x, by by_contra hnot; exact hx (mem_sdiff.mpr ⟨mem_univ x, hnot⟩)⟩
        left_inv := by
          rintro (⟨x, hx⟩ | ⟨x, hx⟩)
          · simp [hx]
          · have hx' : x ∉ S := fun h => (mem_sdiff.mp h).2 hx
            simp [hx']
        right_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx] }
    let e : Fin (m + 2) ≃ Fin r := eSum.trans ePart
    let B : Fin m → Finset α := fun i => A (eS i).1
    have hcomp : A ∘ e = Fin.append B ![A a, A b] := by
      funext idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp [e, eSum, ePart, B, Fin.append_left]
      · fin_cases j <;> simp [e, eSum, ePart, e2, Fin.append_right]
    have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (B i) (B j) := fun i j hij => by
      by_contra hnd
      have hne_idx : (eS i).1 ≠ (eS j).1 := fun h => hij (eS.injective (Subtype.ext h))
      have hadj : (intersectionGraph A).Adj (eS i).1 (eS j).1 :=
        ⟨hne_idx, Finset.not_disjoint_iff_nonempty_inter.mp hnd⟩
      have hiS := (mem_sdiff.mp (eS i).2).2; have hjS := (mem_sdiff.mp (eS j).2).2
      simp only [mem_insert, mem_singleton, not_or] at hiS hjS
      rcases hab _ _ hadj with h | h | h | h
      · exact hiS.1 h
      · exact hiS.2 h
      · exact hjS.1 h
      · exact hjS.2 h
    rw [← hittingWeight_comp_equiv e s A, hcomp]
    exact two_centers_over_disjoint_weight_ge_p_sq hs B (A a) (A b)
      (fun i => hU (eS i).1) (hU a) (hU b) hdisj

end CombinatorialTypeC

end BipartiteChoice
