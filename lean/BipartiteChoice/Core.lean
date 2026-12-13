import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import BipartiteChoice.CoreBase

/-!
# BipartiteChoice — Module 1b: Graph Structure & Deficit-1/2 Core (`BipartiteChoice/Core.lean`)

Imports and re-exports `BipartiteChoice.CoreBase` (exponential limits, hitting-set API,
disjoint-union factorization, strong-induction `Theorem 2.2`, ERT non-vacuity, direct
`t_2(ℓ) ≤ U_2(ℓ)` completion, and squeeze-limit combiner), and proves:
1. `Lemma 6.1` (`lem:matching`): `ν(I(A)) ≤ δ(A)` (`matching_le_deficit`).
2. `Lemma 7.1` (`lem:deficitone`): 4-line star bound + exact triangle identity (`star_weight_ge_p`,
   `triangle_weight_ge_eleven_sixteenths`, `connected_deficit_one_weight_ge_p`).
3. Connected deficit-2 reduction (`deficit_le_two_reduction`).
4. Elementary proof of `Lemma 7.4` (`lem:nu2`) without Tutte–Berge (`connected_nu_le_two_trichotomy`).
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Matching Obstruction (`lem:matching`), Deficit-1 (`lem:deficitone`) & Connected Reduction -/

section MatchingAndDeficitOne

variable {α : Type*} [DecidableEq α]

/-- Graph `G` on `Fin r` has a matching of size `m`. -/
def HasMatching {r : ℕ} (G : SimpleGraph (Fin r)) (m : ℕ) : Prop :=
  ∃ (u v : Fin m → Fin r),
    (∀ t : Fin m, G.Adj (u t) (v t)) ∧
    Function.Injective u ∧ Function.Injective v ∧
    (∀ t₁ t₂ : Fin m, u t₁ ≠ v t₂)

/-- **Lemma 6.1 (`arXiv:2612.00371v1` `lem:matching`):** `ν(I(A)) ≤ δ(A)`. -/
theorem matching_le_deficit {r m : ℕ} {A : Fin r → Finset α}
    (hA : AllNonempty A) (hM : HasMatching (intersectionGraph A) m) :
    m ≤ deficit A := by
  obtain ⟨u, v, hadj, hu, hv, huv⟩ := hM
  have hshared : ∀ t : Fin m, (A (u t) ∩ A (v t)).Nonempty := fun t => (hadj t).2
  choose c hc using hshared
  choose d hd using hA
  let U : Finset (Fin r) := Finset.univ.image u
  let V : Finset (Fin r) := Finset.univ.image v
  have hUV : Disjoint U V := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨t₁, _, rfl⟩ := mem_image.mp hx1; obtain ⟨t₂, _, h2⟩ := mem_image.mp hx2
    exact huv t₁ t₂ h2.symm
  have hcardUV : (U ∪ V).card = 2 * m := by
    rw [card_union_of_disjoint hUV, card_image_of_injective _ hu, card_image_of_injective _ hv]
    simp; omega
  let W : Finset (Fin r) := Finset.univ \ (U ∪ V)
  have hcardW : W.card + 2 * m = r := by
    have hsub : U ∪ V ⊆ Finset.univ := subset_univ _
    have := card_sdiff_add_card_eq_card hsub
    simpa [W, hcardUV] using this
  let T : Finset α := Finset.univ.image c ∪ W.image d
  have hThit : ∀ i : Fin r, (T ∩ A i).Nonempty := by
    intro i
    by_cases hi : i ∈ U ∪ V
    · rcases mem_union.mp hi with hiU | hiV
      · obtain ⟨t, _, rfl⟩ := mem_image.mp hiU
        exact ⟨c t, mem_inter.mpr ⟨mem_union_left _ (mem_image.mpr ⟨t, mem_univ t, rfl⟩),
          (mem_inter.mp (hc t)).1⟩⟩
      · obtain ⟨t, _, rfl⟩ := mem_image.mp hiV
        exact ⟨c t, mem_inter.mpr ⟨mem_union_left _ (mem_image.mpr ⟨t, mem_univ t, rfl⟩),
          (mem_inter.mp (hc t)).2⟩⟩
    · have hiW : i ∈ W := mem_sdiff.mpr ⟨mem_univ i, hi⟩
      exact ⟨d i, mem_inter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨i, hiW, rfl⟩), hd i⟩⟩
  have hTcard : T.card ≤ r - m := by
    have h1 : T.card ≤ (Finset.univ.image c).card + (W.image d).card := card_union_le _ _
    have h2 : (Finset.univ.image c).card ≤ m := le_trans card_image_le (by simp)
    have h3 : (W.image d).card ≤ W.card := card_image_le
    omega
  have htau : tau A ≤ r - m := le_trans (tau_le_of_hits_all hThit) hTcard
  unfold deficit; omega

lemma no_matching_one_of_deficit_zero {r : ℕ} {A : Fin r → Finset α}
    (hA : AllNonempty A) (hdef : deficit A = 0) :
    ∀ i j : Fin r, i ≠ j → Disjoint (A i) (A j) := by
  intro i j hij
  by_contra hnd
  rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
  have hM : HasMatching (intersectionGraph A) 1 :=
    ⟨fun _ => i, fun _ => j, fun _ => ⟨hij, hnd⟩,
     fun a b _ => Subsingleton.elim a b, fun a b _ => Subsingleton.elim a b,
     fun _ _ h => hij h⟩
  have := matching_le_deficit hA hM
  omega

lemma deficit_zero_weight_one {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (hU : IsUniform s A) (hdef : deficit A = 0) :
    hittingWeight s A = 1 :=
  pairwise_disjoint_weight_one hs A hU
    (no_matching_one_of_deficit_zero (isUniform_allNonempty hs hU) hdef)

lemma no_triple_color_of_deficit_one {r : ℕ} {A : Fin r → Finset α}
    (hA : AllNonempty A) (hdef : deficit A ≤ 1)
    {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (A i ∩ A j ∩ A k).Nonempty → False := by
  rintro ⟨c, hc⟩
  have hc1 : c ∈ A i := (mem_inter.mp (mem_inter.mp hc).1).1
  have hc2 : c ∈ A j := (mem_inter.mp (mem_inter.mp hc).1).2
  have hc3 : c ∈ A k := (mem_inter.mp hc).2
  choose d hd using hA
  let S : Finset (Fin r) := {i, j, k}
  have hScard : S.card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hjk]
    · simp [hij, hik]
  let W : Finset (Fin r) := Finset.univ \ S
  have hWcard : W.card + 3 = r := by
    have := card_sdiff_add_card_eq_card (subset_univ S)
    simpa [W, hScard] using this
  let T : Finset α := insert c (W.image d)
  have hhit : ∀ idx : Fin r, (T ∩ A idx).Nonempty := by
    intro idx
    by_cases hidx : idx ∈ S
    · simp only [S, mem_insert, mem_singleton] at hidx
      rcases hidx with rfl | rfl | rfl
      · exact ⟨c, mem_inter.mpr ⟨mem_insert_self _ _, hc1⟩⟩
      · exact ⟨c, mem_inter.mpr ⟨mem_insert_self _ _, hc2⟩⟩
      · exact ⟨c, mem_inter.mpr ⟨mem_insert_self _ _, hc3⟩⟩
    · have hw : idx ∈ W := mem_sdiff.mpr ⟨mem_univ idx, hidx⟩
      exact ⟨d idx, mem_inter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨idx, hw, rfl⟩), hd idx⟩⟩
  have hTcard : T.card ≤ r - 2 := by
    have h1 : T.card ≤ (W.image d).card + 1 := card_insert_le c (W.image d)
    have h2 : (W.image d).card ≤ W.card := card_image_le
    omega
  have htau := le_trans (tau_le_of_hits_all hhit) hTcard
  unfold deficit at hdef; omega

/-- Helper to build a 2-matching from two vertex-disjoint edges. -/
lemma hasMatching_two_of_edges {r : ℕ} {G : SimpleGraph (Fin r)}
    {a b c d : Fin r} (h1 : G.Adj a b) (h2 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    HasMatching G 2 := by
  refine ⟨![a, c], ![b, d], ?_, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> simpa using ‹_›
  · intro t₁ t₂ heq; fin_cases t₁ <;> fin_cases t₂ <;> simp_all
  · intro t₁ t₂ heq; fin_cases t₁ <;> fin_cases t₂ <;> simp_all
  · intro t₁ t₂ heq; fin_cases t₁ <;> fin_cases t₂
    · exact h1.ne heq
    · exact had heq
    · exact hbc.symm heq
    · exact h2.ne heq

/-- Helper to build a 3-matching from three pairwise vertex-disjoint edges. -/
lemma hasMatching_three_of_edges {r : ℕ} {G : SimpleGraph (Fin r)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : Fin r}
    (h1 : G.Adj a₁ b₁) (h2 : G.Adj a₂ b₂) (h3 : G.Adj a₃ b₃)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (h12c : b₁ ≠ a₂) (h12d : b₁ ≠ b₂)
    (h13a : a₁ ≠ a₃) (h13b : a₁ ≠ b₃) (h13c : b₁ ≠ a₃) (h13d : b₁ ≠ b₃)
    (h23a : a₂ ≠ a₃) (h23b : a₂ ≠ b₃) (h23c : b₂ ≠ a₃) (h23d : b₂ ≠ b₃) :
    HasMatching G 3 := by
  refine ⟨![a₁, a₂, a₃], ![b₁, b₂, b₃], ?_, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> assumption
  · intro t₁ t₂ heq; fin_cases t₁ <;> fin_cases t₂ <;> simp_all
  · intro t₁ t₂ heq; fin_cases t₁ <;> fin_cases t₂ <;> simp_all
  · intro t₁ t₂ heq; fin_cases t₁ <;> fin_cases t₂
    · exact h1.ne heq
    · exact h12b heq
    · exact h13b heq
    · exact h12c.symm heq
    · exact h2.ne heq
    · exact h23b heq
    · exact h13c.symm heq
    · exact h23c.symm heq
    · exact h3.ne heq

/-- Any walk starting outside `S` and ending in `S` contains a boundary edge entering `S`. -/
lemma walk_enter_finset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u v : V} (p : G.Walk u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ x y : V, x ∉ S ∧ y ∈ S ∧ G.Adj x y := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons x y z hxy _ ih =>
    by_cases hy : y ∈ S
    · exact ⟨x, y, hu, hy, hxy⟩
    · exact ih hy hv

/-- A walk between distinct vertices yields a neighbor of the start vertex. -/
lemma walk_first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hne : u ≠ v) :
    ∃ b : V, G.Adj u b := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons hab _ => exact ⟨_, hab⟩

/-- A connected graph on `Fin r` (`r ≥ 2`) with `ν(G) ≤ 1` is either a star or has `r = 3`. -/
lemma connected_nu_le_one_star_or_triangle {r : ℕ} (hr : 2 ≤ r)
    (G : SimpleGraph (Fin r)) (hconn : G.Connected) (hno2 : ¬ HasMatching G 2) :
    (∃ c : Fin r, ∀ u v : Fin r, G.Adj u v → u = c ∨ v = c) ∨ r = 3 := by
  let a : Fin r := ⟨0, by omega⟩
  let a1 : Fin r := ⟨1, by omega⟩
  have ha1 : a ≠ a1 := by simp [a, a1, Fin.ext_iff]
  obtain ⟨p⟩ := hconn a a1
  obtain ⟨b, hab⟩ := walk_first_adj p ha1
  have hab_ne : a ≠ b := hab.ne
  by_cases ha : ∀ u v : Fin r, G.Adj u v → u = a ∨ v = a
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ u v : Fin r, G.Adj u v → u = b ∨ v = b
  · exact Or.inl ⟨b, hb⟩
  push Not at ha hb
  obtain ⟨u₁, v₁, huv₁, hu₁a, hv₁a⟩ := ha
  obtain ⟨u₂, v₂, huv₂, hu₂b, hv₂b⟩ := hb
  have h1_touch_b : u₁ = b ∨ v₁ = b := by
    by_contra hnb; push Not at hnb
    exact hno2 (hasMatching_two_of_edges hab huv₁ hu₁a.symm hv₁a.symm
      (Ne.symm hnb.1) (Ne.symm hnb.2))
  have h2_touch_a : u₂ = a ∨ v₂ = a := by
    by_contra hna; push Not at hna
    exact hno2 (hasMatching_two_of_edges hab huv₂ (Ne.symm hna.1) (Ne.symm hna.2)
      hu₂b.symm hv₂b.symm)
  obtain ⟨c, hbc, hca, hcb⟩ : ∃ c : Fin r, G.Adj b c ∧ c ≠ a ∧ c ≠ b := by
    rcases h1_touch_b with rfl | rfl
    · exact ⟨v₁, huv₁, hv₁a, huv₁.ne.symm⟩
    · exact ⟨u₁, huv₁.symm, hu₁a, huv₁.ne⟩
  obtain ⟨d, had, hda, hdb⟩ : ∃ d : Fin r, G.Adj a d ∧ d ≠ a ∧ d ≠ b := by
    rcases h2_touch_a with rfl | rfl
    · exact ⟨v₂, huv₂, huv₂.ne.symm, hv₂b⟩
    · exact ⟨u₂, huv₂.symm, huv₂.ne, hu₂b⟩
  have hdc : d = c := by
    by_contra hne
    exact hno2 (hasMatching_two_of_edges had hbc hab_ne hca.symm hdb hne)
  subst hdc
  right
  have hsub : (Finset.univ : Finset (Fin r)) ⊆ {a, b, d} := by
    intro w _
    by_contra hw
    obtain ⟨q⟩ := hconn w a
    obtain ⟨x, y, hx, hy, hxy⟩ := walk_enter_finset q hw (by simp)
    simp only [mem_insert, mem_singleton, not_or] at hx
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hno2 (hasMatching_two_of_edges hxy hbc hx.2.1 hx.2.2 hab_ne had.ne)
    · exact hno2 (hasMatching_two_of_edges hxy had hx.1 hx.2.2 hab_ne.symm hbc.ne)
    · exact hno2 (hasMatching_two_of_edges hxy hab hx.1 hx.2.1 had.ne.symm hbc.ne.symm)
  have hcard_le : r ≤ 3 := by
    calc r = (Finset.univ : Finset (Fin r)).card := by simp
      _ ≤ ({a, b, d} : Finset (Fin r)).card := card_le_card hsub
      _ ≤ 3 := by
        have h1 := card_insert_le a ({b, d} : Finset (Fin r))
        have h2 := card_insert_le b ({d} : Finset (Fin r))
        simp at h1 h2; omega
  have hcard_ge : 3 ≤ r := by
    have h3 : ({a, b, d} : Finset (Fin r)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hdb.symm]
      · simp [hab_ne, hda.symm]
    calc 3 = ({a, b, d} : Finset (Fin r)).card := h3.symm
      _ ≤ (Finset.univ : Finset (Fin r)).card := card_le_univ _
      _ = r := by simp
  omega

/-- **Reusable Pure-Real Triangle Weight Identity (`Lemma 7.1` + Type `T` `w ≥ 11/16`):**
    If `X, Y, Z, u, v, w ∈ [0, 1]` satisfy `u = 1 - X - Y`, `v = 1 - X - Z`, `w = 1 - Y - Z`,
    then `11 / 16 ≤ X + Y + Z - X * Y - X * Z - Y * Z + u * v * w`. -/
theorem triangle_weight_ge_eleven_sixteenths {X Y Z u v w : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h1 : u = 1 - X - Y) (h2 : v = 1 - X - Z) (h3 : w = 1 - Y - Z) :
    (11 / 16 : ℝ) ≤ X + Y + Z - X * Y - X * Z - Y * Z + u * v * w := by
  have hX : X = (1 - u - v + w) / 2 := by linarith
  have hY : Y = (1 - u + v - w) / 2 := by linarith
  have hZ : Z = (1 + u - v - w) / 2 := by linarith
  have hid : 4 * (X + Y + Z - X * Y - X * Z - Y * Z + u * v * w) =
      3 + (w - u - v + 2 * u * v) ^ 2 - 4 * (u * (1 - u)) * (v * (1 - v)) := by
    rw [hX, hY, hZ]; ring
  have hu_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hv_le : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have hu_nn : 0 ≤ u * (1 - u) := by nlinarith
  have hv_nn : 0 ≤ v * (1 - v) := by nlinarith
  have hprod : 4 * (u * (1 - u)) * (v * (1 - v)) ≤ 1 / 4 := by nlinarith
  have hsq : 0 ≤ (w - u - v + 2 * u * v) ^ 2 := sq_nonneg _
  linarith

/-- **Star weight lower bound (`Lemma 7.1`, 4-line exponential proof):**
    Any `s`-uniform star family (`s ≥ 1`) satisfies `pConst ≤ hittingWeight s A`. -/
theorem star_weight_ge_p {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (hU : IsUniform s A) (c₀ : Fin r)
    (hstar : ∀ i j : Fin r, (intersectionGraph A).Adj i j → i = c₀ ∨ j = c₀) :
    pConst ≤ hittingWeight s A := by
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
  have hz_nn : 0 ≤ z := sum_nonneg (fun i _ => by positivity)
  have hprod_le : ∏ i : L, (1 - si i) ≤ Real.exp (-z) := by
    calc ∏ i : L, (1 - si i) ≤ ∏ i : L, Real.exp (-si i) := by
          gcongr with i _
          · intro i _
            have hle : (A c₀ ∩ A i.1).card ≤ s := by rw [← hU i.1]; exact card_le_card inter_subset_right
            have : si i ≤ 1 := by simp only [si]; rw [div_le_one hs_pos]; exact_mod_cast hle
            linarith
          · simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-si i)
      _ = Real.exp (∑ i : L, -si i) := (Real.exp_sum _ _).symm
      _ = Real.exp (-z) := by simp [z, sum_neg_distrib]
  have hz_exp : z * Real.exp (-z) ≤ Real.exp (-1) := by
    have h1 : z ≤ Real.exp (z - 1) := by
      have := Real.add_one_le_exp (z - 1); linarith
    calc z * Real.exp (-z) ≤ Real.exp (z - 1) * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have hfinal : pConst ≤ 1 - z * ∏ i : L, (1 - si i) := by
    unfold pConst
    have : z * ∏ i : L, (1 - si i) ≤ z * Real.exp (-z) :=
      mul_le_mul_of_nonneg_left hprod_le hz_nn
    linarith
  linarith [hW_ge, hW_formula]

/-- **Triangle weight lower bound (`Lemma 7.1`):** Any `s`-uniform 3-list family (`s ≥ 1`)
    with no triple-shared color satisfies `11 / 16 ≤ hittingWeight s A`. -/
theorem triangle_family_weight_ge_eleven_sixteenths {s : ℕ} (hs : 1 ≤ s) (A : Fin 3 → Finset α)
    (hU : IsUniform s A) (hno3 : A 0 ∩ A 1 ∩ A 2 = ∅) :
    (11 / 16 : ℝ) ≤ hittingWeight s A := by
  let I01 := A 0 ∩ A 1; let I02 := A 0 ∩ A 2; let I12 := A 1 ∩ A 2
  let P0 := A 0 \ (A 1 ∪ A 2); let P1 := A 1 \ (A 0 ∪ A 2); let P2 := A 2 \ (A 0 ∪ A 1)
  let Q1 := A 1 \ A 0
  have hno3' : ∀ x, x ∈ A 0 → x ∈ A 1 → x ∉ A 2 := fun x h0 h1 h2 =>
    Finset.notMem_empty x (hno3 ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨h0, h1⟩, h2⟩)
  let mkPair (S₁ S₂ : Finset α) : Finset (Finset α) := (S₁ ×ˢ S₂).image (fun p => {p.1, p.2})
  -- 4 pairwise-disjoint subfamilies of minimalHittingSets A totaling X + Y(1-X) + Z(1-X-Y) + uvw:
  let G1 := mkPair I01 (A 2); let G2 := mkPair I02 Q1; let G3 := mkPair I12 P0
  let G4 : Finset (Finset α) := ((P0 ×ˢ P1) ×ˢ P2).image (fun p => {p.1.1, p.1.2, p.2})
  have d01_A2 : Disjoint I01 (A 2) := Finset.disjoint_left.mpr fun x h1 h2 =>
    hno3' x (mem_inter.mp h1).1 (mem_inter.mp h1).2 h2
  have d02_Q1 : Disjoint I02 Q1 := Finset.disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have d12_P0 : Disjoint I12 P0 := Finset.disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h2).2 (mem_union_left _ (mem_inter.mp h1).1)
  have hd01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun x h0 h1 =>
    (mem_sdiff.mp h1).2 (mem_union_left _ (mem_sdiff.mp h0).1)
  have hd02 : Disjoint P0 P2 := Finset.disjoint_left.mpr fun x h0 h2 =>
    (mem_sdiff.mp h2).2 (mem_union_left _ (mem_sdiff.mp h0).1)
  have hd12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun x h1 h2 =>
    (mem_sdiff.mp h2).2 (mem_union_right _ (mem_sdiff.mp h1).1)
  have hmk_sum : ∀ (S₁ S₂ : Finset α), Disjoint S₁ S₂ →
      ∑ T ∈ mkPair S₁ S₂, ((s : ℝ) ^ T.card)⁻¹ =
        (S₁.card : ℝ) * (S₂.card : ℝ) * ((s : ℝ) ^ 2)⁻¹ := by
    intro S₁ S₂ hd
    have hinj : ∀ p₁ ∈ S₁ ×ˢ S₂, ∀ p₂ ∈ S₁ ×ˢ S₂,
        ({p₁.1, p₁.2} : Finset α) = {p₂.1, p₂.2} → p₁ = p₂ := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      obtain ⟨ha1, hb1⟩ := mem_product.mp h1; obtain ⟨ha2, hb2⟩ := mem_product.mp h2
      dsimp only at ha1 hb1 ha2 hb2 heq
      have ha_eq : a₁ = a₂ := by
        rcases mem_insert.mp (heq ▸ mem_insert_self a₁ {b₁}) with rfl | hb
        · rfl
        · exact (Finset.disjoint_left.mp hd ha1 (mem_singleton.mp hb ▸ hb2)).elim
      have hb_eq : b₁ = b₂ := by
        rcases mem_insert.mp (heq ▸ mem_insert_of_mem (mem_singleton_self b₁)) with rfl | hb
        · exact (Finset.disjoint_right.mp hd hb1 ha2).elim
        · exact mem_singleton.mp hb
      exact Prod.ext ha_eq hb_eq
    rw [sum_image hinj]
    have hcongr : ∑ p ∈ S₁ ×ˢ S₂, ((s : ℝ) ^ ({p.1, p.2} : Finset α).card)⁻¹ =
        ∑ _p ∈ S₁ ×ˢ S₂, ((s : ℝ) ^ 2)⁻¹ := by
      refine sum_congr rfl (fun ⟨a, b⟩ hab => ?_)
      obtain ⟨ha, hb⟩ := mem_product.mp hab; dsimp only at ha hb ⊢
      have hne : a ≠ b := fun h => Finset.disjoint_left.mp hd ha (h ▸ hb)
      rw [card_pair hne]
    rw [hcongr, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
  have hG4_sum : ∑ T ∈ G4, ((s : ℝ) ^ T.card)⁻¹ =
      (P0.card : ℝ) * (P1.card : ℝ) * (P2.card : ℝ) * ((s : ℝ) ^ 3)⁻¹ := by
    have hinj4 : ∀ p₁ ∈ (P0 ×ˢ P1) ×ˢ P2, ∀ p₂ ∈ (P0 ×ˢ P1) ×ˢ P2,
        ({p₁.1.1, p₁.1.2, p₁.2} : Finset α) = {p₂.1.1, p₂.1.2, p₂.2} → p₁ = p₂ := by
      rintro ⟨⟨a₁, b₁⟩, c₁⟩ h1 ⟨⟨a₂, b₂⟩, c₂⟩ h2 heq
      obtain ⟨h1a, hc1⟩ := mem_product.mp h1; obtain ⟨ha1, hb1⟩ := mem_product.mp h1a
      obtain ⟨h2a, hc2⟩ := mem_product.mp h2; obtain ⟨ha2, hb2⟩ := mem_product.mp h2a
      dsimp only at ha1 hb1 hc1 ha2 hb2 hc2 heq
      have ha : a₁ = a₂ := by
        have hm : a₁ ∈ ({a₂, b₂, c₂} : Finset α) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rfl
        · exact (Finset.disjoint_left.mp hd01 ha1 hb2).elim
        · exact (Finset.disjoint_left.mp hd02 ha1 hc2).elim
      have hb : b₁ = b₂ := by
        have hm : b₁ ∈ ({a₂, b₂, c₂} : Finset α) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact (Finset.disjoint_right.mp hd01 hb1 ha2).elim
        · rfl
        · exact (Finset.disjoint_left.mp hd12 hb1 hc2).elim
      have hc : c₁ = c₂ := by
        have hm : c₁ ∈ ({a₂, b₂, c₂} : Finset α) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact (Finset.disjoint_right.mp hd02 hc1 ha2).elim
        · exact (Finset.disjoint_right.mp hd12 hc1 hb2).elim
        · rfl
      exact Prod.ext (Prod.ext ha hb) hc
    rw [sum_image hinj4]
    have hcongr : ∑ p ∈ (P0 ×ˢ P1) ×ˢ P2, ((s : ℝ) ^ ({p.1.1, p.1.2, p.2} : Finset α).card)⁻¹ =
        ∑ _p ∈ (P0 ×ˢ P1) ×ˢ P2, ((s : ℝ) ^ 3)⁻¹ := by
      refine sum_congr rfl (fun ⟨⟨a, b⟩, c⟩ h => ?_)
      obtain ⟨hab, hc⟩ := mem_product.mp h; obtain ⟨ha, hb⟩ := mem_product.mp hab
      dsimp only at ha hb hc ⊢
      have hne1 : a ≠ b := fun e => Finset.disjoint_left.mp hd01 ha (e ▸ hb)
      have hne2 : a ≠ c := fun e => Finset.disjoint_left.mp hd02 ha (e ▸ hc)
      have hne3 : b ≠ c := fun e => Finset.disjoint_left.mp hd12 hb (e ▸ hc)
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
    rw [hcongr, sum_const, nsmul_eq_mul, card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  have hsub_all : G1 ∪ G2 ∪ G3 ∪ G4 ⊆ minimalHittingSets A := by
    have memU : ∀ (i : Fin 3) {x}, x ∈ A i → x ∈ colorSet A := fun i _ hx =>
      mem_biUnion.mpr ⟨i, mem_univ i, hx⟩
    have hit_pair : ∀ a b : α, a ∈ colorSet A → b ∈ colorSet A →
        (∀ i : Fin 3, a ∈ A i ∨ b ∈ A i) →
        (∃ i : Fin 3, a ∈ A i ∧ b ∉ A i) → (∃ j : Fin 3, b ∈ A j ∧ a ∉ A j) →
        ({a, b} : Finset α) ∈ minimalHittingSets A := by
      intro a b haU hbU hcov ⟨i, hai, hbi⟩ ⟨j, hbj, haj⟩
      rw [mem_minimalHittingSets_iff_private]
      refine ⟨⟨fun x hx => by rcases mem_insert.mp hx with rfl | hx'; exact haU; exact mem_singleton.mp hx' ▸ hbU,
               fun k => by rcases hcov k with hak | hbk
                           · exact ⟨a, mem_inter.mpr ⟨by simp, hak⟩⟩
                           · exact ⟨b, mem_inter.mpr ⟨by simp, hbk⟩⟩⟩, fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl | hx'
      · refine ⟨i, Finset.ext fun y => ?_⟩; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun hy => (hbi (hy ▸ h2)).elim), fun h => ⟨Or.inl h, h ▸ hai⟩⟩
      · rw [mem_singleton.mp hx']
        refine ⟨j, Finset.ext fun y => ?_⟩; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hy => (haj (hy ▸ h2)).elim) id, fun h => ⟨Or.inr h, h ▸ hbj⟩⟩
    intro T hT; simp only [mem_union] at hT
    rcases hT with ((h | h) | h) | h
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hb2⟩ := mem_product.mp hab; dsimp only at ha hb2 ⊢
      obtain ⟨ha0, ha1⟩ := mem_inter.mp ha
      have hpriv_a : ∃ i : Fin 3, a ∈ A i ∧ b ∉ A i := by
        by_cases hb0 : b ∈ A 0
        · exact ⟨1, ha1, fun hb1 => hno3' b hb0 hb1 hb2⟩
        · exact ⟨0, ha0, hb0⟩
      exact hit_pair a b (memU 0 ha0) (memU 2 hb2)
        (fun k => by fin_cases k; exact Or.inl ha0; exact Or.inl ha1; exact Or.inr hb2)
        hpriv_a ⟨2, hb2, hno3' a ha0 ha1⟩
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hb⟩ := mem_product.mp hab; dsimp only at ha hb ⊢
      obtain ⟨ha0, ha2⟩ := mem_inter.mp ha; obtain ⟨hb1, hbnot0⟩ := mem_sdiff.mp hb
      exact hit_pair a b (memU 0 ha0) (memU 1 hb1)
        (fun k => by fin_cases k; exact Or.inl ha0; exact Or.inr hb1; exact Or.inl ha2)
        ⟨0, ha0, hbnot0⟩ ⟨1, hb1, fun ha1 => hno3' a ha0 ha1 ha2⟩
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hb⟩ := mem_product.mp hab; dsimp only at ha hb ⊢
      obtain ⟨ha1, ha2⟩ := mem_inter.mp ha; obtain ⟨hb0, hbN⟩ := mem_sdiff.mp hb
      exact hit_pair a b (memU 1 ha1) (memU 0 hb0)
        (fun k => by fin_cases k; exact Or.inr hb0; exact Or.inl ha1; exact Or.inl ha2)
        ⟨1, ha1, fun h => hbN (mem_union_left _ h)⟩ ⟨0, hb0, fun ha0 => hno3' a ha0 ha1 ha2⟩
    · obtain ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩ := mem_image.mp h
      obtain ⟨hab, hc⟩ := mem_product.mp habc; obtain ⟨ha, hb⟩ := mem_product.mp hab
      dsimp only at ha hb hc ⊢
      obtain ⟨ha0, haN⟩ := mem_sdiff.mp ha; obtain ⟨hb1, hbN⟩ := mem_sdiff.mp hb
      obtain ⟨hc2, hcN⟩ := mem_sdiff.mp hc
      rw [mem_minimalHittingSets_iff_private]
      refine ⟨⟨fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact memU 0 ha0
          · exact memU 1 hb1
          · exact memU 2 hc2,
        fun k => by fin_cases k
                    · exact ⟨a, mem_inter.mpr ⟨by simp, ha0⟩⟩
                    · exact ⟨b, mem_inter.mpr ⟨by simp, hb1⟩⟩
                    · exact ⟨c, mem_inter.mpr ⟨by simp, hc2⟩⟩⟩, fun x hx => ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨0, Finset.ext fun y => ?_⟩; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hy, hy0⟩ => hy.elim id (fun h => h.elim (fun e => (hbN (mem_union_left _ (e ▸ hy0))).elim)
          (fun e => (hcN (mem_union_left _ (e ▸ hy0))).elim)), fun e => ⟨Or.inl e, e ▸ ha0⟩⟩
      · refine ⟨1, Finset.ext fun y => ?_⟩; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hy, hy1⟩ => hy.elim (fun e => (haN (mem_union_left _ (e ▸ hy1))).elim)
          (fun h => h.elim id (fun e => (hcN (mem_union_right _ (e ▸ hy1))).elim)),
          fun e => ⟨Or.inr (Or.inl e), e ▸ hb1⟩⟩
      · refine ⟨2, Finset.ext fun y => ?_⟩; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hy, hy2⟩ => hy.elim (fun e => (haN (mem_union_right _ (e ▸ hy2))).elim)
          (fun h => h.elim (fun e => (hbN (mem_union_right _ (e ▸ hy2))).elim) id),
          fun e => ⟨Or.inr (Or.inr e), e ▸ hc2⟩⟩
  have hD12 : Disjoint G1 G2 := by
    rw [Finset.disjoint_left]; intro T h1 h2
    obtain ⟨⟨a, _⟩, hab, rfl⟩ := mem_image.mp h1; obtain ⟨ha, _⟩ := mem_product.mp hab
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := mem_image.mp h2; obtain ⟨hc, hd⟩ := mem_product.mp hcd
    dsimp only at ha hc hd heq
    have hm : a ∈ ({c, d} : Finset α) := heq ▸ by simp
    rcases mem_insert.mp hm with rfl | h'
    · exact hno3' a (mem_inter.mp ha).1 (mem_inter.mp ha).2 (mem_inter.mp hc).2
    · exact (mem_sdiff.mp hd).2 (mem_singleton.mp h' ▸ (mem_inter.mp ha).1)
  have hD12_3 : Disjoint (G1 ∪ G2) G3 := by
    rw [Finset.disjoint_left]; intro T h12 h3
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := mem_image.mp h3; obtain ⟨hc, hd⟩ := mem_product.mp hcd
    dsimp only at hc hd heq
    rcases mem_union.mp h12 with h1 | h2
    · obtain ⟨⟨a, _⟩, hab, rfl⟩ := mem_image.mp h1; obtain ⟨ha, _⟩ := mem_product.mp hab
      dsimp only at ha heq
      rcases mem_insert.mp (heq ▸ mem_insert_self a _) with rfl | h'
      · exact hno3' a (mem_inter.mp ha).1 (mem_inter.mp ha).2 (mem_inter.mp hc).2
      · exact (mem_sdiff.mp hd).2 (mem_union_left _ (mem_singleton.mp h' ▸ (mem_inter.mp ha).2))
    · obtain ⟨⟨a, _⟩, hab, rfl⟩ := mem_image.mp h2; obtain ⟨ha, _⟩ := mem_product.mp hab
      dsimp only at ha heq
      rcases mem_insert.mp (heq ▸ mem_insert_self a _) with rfl | h'
      · exact hno3' a (mem_inter.mp ha).1 (mem_inter.mp hc).1 (mem_inter.mp ha).2
      · exact (mem_sdiff.mp hd).2 (mem_union_right _ (mem_singleton.mp h' ▸ (mem_inter.mp ha).2))
  have hD_4 : Disjoint (G1 ∪ G2 ∪ G3) G4 := by
    have hd_pair : ∀ (S₁ S₂ : Finset α), Disjoint (mkPair S₁ S₂) G4 := by
      intro S₁ S₂; rw [Finset.disjoint_left]; intro T h1 h2
      obtain ⟨⟨a, b⟩, _, rfl⟩ := mem_image.mp h1
      obtain ⟨⟨⟨x, y⟩, z⟩, hxyz, heq⟩ := mem_image.mp h2
      obtain ⟨hxy, hz⟩ := mem_product.mp hxyz; obtain ⟨hx, hy⟩ := mem_product.mp hxy
      dsimp only at hx hy hz heq
      have hcard2 : ({a, b} : Finset α).card ≤ 2 := card_le_two
      have hne1 : x ≠ y := fun e => Finset.disjoint_left.mp hd01 hx (e ▸ hy)
      have hne2 : x ≠ z := fun e => Finset.disjoint_left.mp hd02 hx (e ▸ hz)
      have hne3 : y ≠ z := fun e => Finset.disjoint_left.mp hd12 hy (e ▸ hz)
      have hcard3 : ({x, y, z} : Finset α).card = 3 := by
        rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
      rw [← heq] at hcard2; omega
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd_pair _ _, hd_pair _ _⟩, hd_pair _ _⟩
  have hsum_ge :
      (I01.card : ℝ) * ((A 2).card : ℝ) * ((s : ℝ) ^ 2)⁻¹ +
      (I02.card : ℝ) * (Q1.card : ℝ) * ((s : ℝ) ^ 2)⁻¹ +
      (I12.card : ℝ) * (P0.card : ℝ) * ((s : ℝ) ^ 2)⁻¹ +
      (P0.card : ℝ) * (P1.card : ℝ) * (P2.card : ℝ) * ((s : ℝ) ^ 3)⁻¹ ≤ hittingWeight s A := by
    rw [← hmk_sum I01 (A 2) d01_A2, ← hmk_sum I02 Q1 d02_Q1, ← hmk_sum I12 P0 d12_P0, ← hG4_sum]
    unfold hittingWeight
    rw [← sum_union hD12, ← sum_union hD12_3, ← sum_union hD_4]
    exact sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => by positivity)
  let X : ℝ := (I01.card : ℝ) / s; let Y : ℝ := (I02.card : ℝ) / s; let Z : ℝ := (I12.card : ℝ) / s
  let u : ℝ := (P0.card : ℝ) / s; let v : ℝ := (P1.card : ℝ) / s; let w : ℝ := (P2.card : ℝ) / s
  have hs_pos : (0 : ℝ) < s := by positivity
  have d01_02 : Disjoint I01 I02 := Finset.disjoint_left.mpr fun x h1 h2 =>
    hno3' x (mem_inter.mp h1).1 (mem_inter.mp h1).2 (mem_inter.mp h2).2
  have d01_12 : Disjoint I01 I12 := Finset.disjoint_left.mpr fun x h1 h2 =>
    hno3' x (mem_inter.mp h1).1 (mem_inter.mp h1).2 (mem_inter.mp h2).2
  have d02_12 : Disjoint I02 I12 := Finset.disjoint_left.mpr fun x h1 h2 =>
    hno3' x (mem_inter.mp h1).1 (mem_inter.mp h2).1 (mem_inter.mp h1).2
  have hP0_card : P0.card + I01.card + I02.card = s := by
    have hp : A 0 = P0 ∪ (I01 ∪ I02) := by
      ext x; simp only [P0, I01, I02, mem_union, mem_sdiff, mem_inter]; tauto
    have hd : Disjoint P0 (I01 ∪ I02) := Finset.disjoint_left.mpr fun x h0 h12 => by
      simp only [P0, I01, I02, mem_sdiff, mem_union, mem_inter] at h0 h12; tauto
    have := congrArg Finset.card hp
    rw [hU 0, card_union_of_disjoint hd, card_union_of_disjoint d01_02] at this; omega
  have hP1_card : P1.card + I01.card + I12.card = s := by
    have hp : A 1 = P1 ∪ (I01 ∪ I12) := by
      ext x; simp only [P1, I01, I12, mem_union, mem_sdiff, mem_inter]; tauto
    have hd : Disjoint P1 (I01 ∪ I12) := Finset.disjoint_left.mpr fun x h1 h12 => by
      simp only [P1, I01, I12, mem_sdiff, mem_union, mem_inter] at h1 h12; tauto
    have := congrArg Finset.card hp
    rw [hU 1, card_union_of_disjoint hd, card_union_of_disjoint d01_12] at this; omega
  have hP2_card : P2.card + I02.card + I12.card = s := by
    have hp : A 2 = P2 ∪ (I02 ∪ I12) := by
      ext x; simp only [P2, I02, I12, mem_union, mem_sdiff, mem_inter]; tauto
    have hd : Disjoint P2 (I02 ∪ I12) := Finset.disjoint_left.mpr fun x h2 h12 => by
      simp only [P2, I02, I12, mem_sdiff, mem_union, mem_inter] at h2 h12; tauto
    have := congrArg Finset.card hp
    rw [hU 2, card_union_of_disjoint hd, card_union_of_disjoint d02_12] at this; omega
  have hQ1_card : Q1.card + I01.card = s := by
    have hp : A 1 = Q1 ∪ I01 := by ext x; simp only [Q1, I01, mem_union, mem_sdiff, mem_inter]; tauto
    have hd : Disjoint Q1 I01 := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
    have := congrArg Finset.card hp; rw [hU 1, card_union_of_disjoint hd] at this; omega
  have hu_eq : u = 1 - X - Y := by
    simp only [u, X, Y]; field_simp [hs_pos.ne']
    have : (P0.card : ℝ) + (I01.card : ℝ) + (I02.card : ℝ) = (s : ℝ) := by exact_mod_cast hP0_card
    linarith
  have hv_eq : v = 1 - X - Z := by
    simp only [v, X, Z]; field_simp [hs_pos.ne']
    have : (P1.card : ℝ) + (I01.card : ℝ) + (I12.card : ℝ) = (s : ℝ) := by exact_mod_cast hP1_card
    linarith
  have hw_eq : w = 1 - Y - Z := by
    simp only [w, Y, Z]; field_simp [hs_pos.ne']
    have : (P2.card : ℝ) + (I02.card : ℝ) + (I12.card : ℝ) = (s : ℝ) := by exact_mod_cast hP2_card
    linarith
  have hQ1_eq : (Q1.card : ℝ) / s = 1 - X := by
    simp only [X]; field_simp [hs_pos.ne']
    have : (Q1.card : ℝ) + (I01.card : ℝ) = (s : ℝ) := by exact_mod_cast hQ1_card
    linarith
  have hu1 : u ≤ 1 := by simp only [u]; rw [div_le_one hs_pos]; exact_mod_cast (by omega : P0.card ≤ s)
  have hv1 : v ≤ 1 := by simp only [v]; rw [div_le_one hs_pos]; exact_mod_cast (by omega : P1.card ≤ s)
  have htri := triangle_weight_ge_eleven_sixteenths (by positivity) hu1 (by positivity) hv1 hu_eq hv_eq hw_eq
  have halg : X + Y + Z - X * Y - X * Z - Y * Z + u * v * w =
      (I01.card : ℝ) * ((A 2).card : ℝ) * ((s : ℝ) ^ 2)⁻¹ +
      (I02.card : ℝ) * (Q1.card : ℝ) * ((s : ℝ) ^ 2)⁻¹ +
      (I12.card : ℝ) * (P0.card : ℝ) * ((s : ℝ) ^ 2)⁻¹ +
      (P0.card : ℝ) * (P1.card : ℝ) * (P2.card : ℝ) * ((s : ℝ) ^ 3)⁻¹ := by
    have hlin : X + Y + Z - X * Y - X * Z - Y * Z + u * v * w =
        X * 1 + Y * (1 - X) + Z * u + u * v * w := by rw [hu_eq]; ring
    rw [hlin, ← hQ1_eq, hU 2]; simp only [X, Y, Z, u, v, w]; field_simp [hs_pos.ne']
  linarith

/-- **Lemma 7.1 (`arXiv:2612.00371v1` `lem:deficitone`):** Every connected `s`-uniform family
    (`s ≥ 1`) with `deficit A = 1` satisfies `pConst ≤ hittingWeight s A`. -/
theorem connected_deficit_one_weight_ge_p {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (hU : IsUniform s A) (hconn : (intersectionGraph A).Connected) (hdef : deficit A = 1) :
    pConst ≤ hittingWeight s A := by
  have hne := isUniform_allNonempty hs hU
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 0 ∨ r = 1 := by omega
    rcases hr1 with rfl | rfl
    · exact (hconn.nonempty.elim fun i => i.elim0)
    · have htau : tau A = 1 := by
        obtain ⟨T, hT, hcard⟩ := exists_min_hittingSet hne
        have hle := card_le_of_mem_minimalHittingSets hT
        have hpos : 1 ≤ T.card := by
          obtain ⟨c, hc⟩ := (mem_minimalHittingSets.mp hT).1.2 0
          exact card_pos.mpr ⟨c, (mem_inter.mp hc).1⟩
        omega
      unfold deficit at hdef; omega
  have hno2 : ¬ HasMatching (intersectionGraph A) 2 := fun hM => by
    have := matching_le_deficit hne hM; omega
  rcases connected_nu_le_one_star_or_triangle hr2 (intersectionGraph A) hconn hno2 with
    ⟨c₀, hstar⟩ | rfl
  · exact star_weight_ge_p hs A hU c₀ hstar
  · have hno3 : A 0 ∩ A 1 ∩ A 2 = ∅ := by
      by_contra hne3
      exact no_triple_color_of_deficit_one hne (le_of_eq hdef)
        (by decide) (by decide) (by decide) (nonempty_iff_ne_empty.mpr hne3)
    exact le_trans pConst_lt_eleven_sixteenths.le
      (triangle_family_weight_ge_eleven_sixteenths hs A hU hno3)

/-- Split a disconnected family into two nonempty color-disjoint subfamilies. -/
lemma split_disconnected {r : ℕ} (hr : 1 ≤ r) (A : Fin r → Finset α)
    (hnot : ¬ (intersectionGraph A).Connected) :
    ∃ (r₁ r₂ : ℕ) (e : Fin (r₁ + r₂) ≃ Fin r) (A₁ : Fin r₁ → Finset α) (A₂ : Fin r₂ → Finset α),
      1 ≤ r₁ ∧ 1 ≤ r₂ ∧ r₁ + r₂ = r ∧
      (∀ i, A (e i) = Fin.append A₁ A₂ i) ∧
      Disjoint (colorSet A₁) (colorSet A₂) := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let S : Finset (Fin r) := Finset.univ.filter (fun j => (intersectionGraph A).Reachable i₀ j)
  let T : Finset (Fin r) := Finset.univ \ S
  have hS_ne : S.Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl i₀⟩⟩
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [not_nonempty_iff_eq_empty] at hTe
    have hconn : (intersectionGraph A).Connected :=
      @SimpleGraph.Connected.mk _ _ (fun u v => by
        have hu : u ∈ S := by
          by_contra h; exact Finset.notMem_empty u (hTe ▸ mem_sdiff.mpr ⟨mem_univ u, h⟩)
        have hv : v ∈ S := by
          by_contra h; exact Finset.notMem_empty v (hTe ▸ mem_sdiff.mpr ⟨mem_univ v, h⟩)
        exact ((mem_filter.mp hu).2.symm).trans (mem_filter.mp hv).2) ⟨i₀⟩
    exact hnot hconn
  have hcard : S.card + T.card = r := by
    have := card_sdiff_add_card_eq_card (subset_univ S)
    simpa [T, add_comm] using this
  let eS : Fin S.card ≃ { x : Fin r // x ∈ S } := (Fintype.equivFinOfCardEq (by simp)).symm
  let eT : Fin T.card ≃ { x : Fin r // x ∈ T } := (Fintype.equivFinOfCardEq (by simp)).symm
  let eSum : Fin (S.card + T.card) ≃ { x : Fin r // x ∈ S } ⊕ { x : Fin r // x ∈ T } :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr eS eT)
  let ePart : { x : Fin r // x ∈ S } ⊕ { x : Fin r // x ∈ T } ≃ Fin r :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · have hx' : x ∉ S := (mem_sdiff.mp hx).2; simp [hx']
      right_inv := by intro x; by_cases hx : x ∈ S <;> simp [hx] }
  let e : Fin (S.card + T.card) ≃ Fin r := eSum.trans ePart
  let A₁ : Fin S.card → Finset α := fun i => A (eS i).1
  let A₂ : Fin T.card → Finset α := fun j => A (eT j).1
  refine ⟨S.card, T.card, e, A₁, A₂, card_pos.mpr hS_ne, card_pos.mpr hT_ne, hcard, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp [e, eSum, ePart, A₁, Fin.append_left]
    · simp [e, eSum, ePart, A₂, Fin.append_right]
  · rw [Finset.disjoint_left]; intro c hc1 hc2
    obtain ⟨i₁, _, hi₁⟩ := mem_biUnion.mp hc1; obtain ⟨i₂, _, hi₂⟩ := mem_biUnion.mp hc2
    have hreach1 : (intersectionGraph A).Reachable i₀ (eS i₁).1 := (mem_filter.mp (eS i₁).2).2
    have hnot2 : ¬ (intersectionGraph A).Reachable i₀ (eT i₂).1 := by
      have h := (mem_sdiff.mp (eT i₂).2).2
      simpa [S] using h
    have hne : (eS i₁).1 ≠ (eT i₂).1 := fun heq => hnot2 (heq ▸ hreach1)
    have hadj : (intersectionGraph A).Adj (eS i₁).1 (eT i₂).1 := ⟨hne, ⟨c, mem_inter.mpr ⟨hi₁, hi₂⟩⟩⟩
    exact hnot2 (hreach1.trans hadj.reachable)

lemma deficit_le_one_weight_ge_p {r s : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (A : Fin r → Finset α)
    (hU : IsUniform s A) (hdef : deficit A ≤ 1) :
    pConst ≤ hittingWeight s A := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hconn : (intersectionGraph A).Connected
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdef with h0 | h1
      · rw [deficit_zero_weight_one hs A hU h0]; exact pConst_lt_one.le
      · exact connected_deficit_one_weight_ge_p hs A hU hconn h1
    · obtain ⟨r₁, r₂, e, A₁, A₂, hr1, hr2, hsum, heq, hdisj⟩ := split_disconnected hr A hconn
      have hcomp : A ∘ e = Fin.append A₁ A₂ := funext heq
      have hU1 : IsUniform s A₁ := fun i => by
        have := congrFun hcomp (Fin.castAdd r₂ i); simp [Fin.append_left] at this; rw [← this]; exact hU _
      have hU2 : IsUniform s A₂ := fun j => by
        have := congrFun hcomp (Fin.natAdd r₁ j); simp [Fin.append_right] at this; rw [← this]; exact hU _
      have hdef_sum : deficit A = deficit A₁ + deficit A₂ := by
        rw [← deficit_comp_equiv e A, hcomp]
        exact deficit_append A₁ A₂ (isUniform_allNonempty hs hU1) (isUniform_allNonempty hs hU2) hdisj
      have hW_mul : hittingWeight s A = hittingWeight s A₁ * hittingWeight s A₂ := by
        rw [← hittingWeight_comp_equiv e s A, hcomp]
        exact hittingWeight_append s A₁ A₂ hdisj
      rw [hW_mul]
      by_cases hd1 : deficit A₁ = 0
      · rw [deficit_zero_weight_one hs A₁ hU1 hd1, one_mul]
        exact ih r₂ (by omega) hr2 A₂ hU2 (by omega)
      · have hd2 : deficit A₂ = 0 := by omega
        rw [deficit_zero_weight_one hs A₂ hU2 hd2, mul_one]
        exact ih r₁ (by omega) hr1 A₁ hU1 (by omega)

/-- **Connected Deficit-2 Reduction (`Corollary 7.5`):** To prove `pConst^2 ≤ hittingWeight s A`
    for all nonempty `s`-uniform families with `deficit A ≤ 2`, it suffices to prove it for
    connected `s`-uniform families with `deficit A = 2`. -/
theorem deficit_le_two_reduction
    (hconn2 : ∀ {r s : ℕ} (A : Fin r → Finset α),
      1 ≤ s → IsUniform s A → (intersectionGraph A).Connected → deficit A = 2 →
      pConst ^ 2 ≤ hittingWeight s A) :
    ∀ {r s : ℕ} (A : Fin r → Finset α),
      1 ≤ s → 1 ≤ r → IsUniform s A → deficit A ≤ 2 →
      pConst ^ 2 ≤ hittingWeight s A := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro s A hs hr hU hdef
    by_cases hconn : (intersectionGraph A).Connected
    · rcases (show deficit A ≤ 1 ∨ deficit A = 2 by omega) with hle1 | h2
      · have hp := deficit_le_one_weight_ge_p hs hr A hU hle1
        have hsq : pConst ^ 2 ≤ pConst := by nlinarith [pConst_pos, pConst_lt_one]
        exact le_trans hsq hp
      · exact hconn2 A hs hU hconn h2
    · obtain ⟨r₁, r₂, e, A₁, A₂, hr1, hr2, hsum, heq, hdisj⟩ := split_disconnected hr A hconn
      have hcomp : A ∘ e = Fin.append A₁ A₂ := funext heq
      have hU1 : IsUniform s A₁ := fun i => by
        have := congrFun hcomp (Fin.castAdd r₂ i); simp [Fin.append_left] at this; rw [← this]; exact hU _
      have hU2 : IsUniform s A₂ := fun j => by
        have := congrFun hcomp (Fin.natAdd r₁ j); simp [Fin.append_right] at this; rw [← this]; exact hU _
      have hdef_sum : deficit A = deficit A₁ + deficit A₂ := by
        rw [← deficit_comp_equiv e A, hcomp]
        exact deficit_append A₁ A₂ (isUniform_allNonempty hs hU1) (isUniform_allNonempty hs hU2) hdisj
      have hW_mul : hittingWeight s A = hittingWeight s A₁ * hittingWeight s A₂ := by
        rw [← hittingWeight_comp_equiv e s A, hcomp]
        exact hittingWeight_append s A₁ A₂ hdisj
      rw [hW_mul]
      by_cases hd1 : deficit A₁ = 0
      · rw [deficit_zero_weight_one hs A₁ hU1 hd1, one_mul]
        exact ih r₂ (by omega) A₂ hs hr2 hU2 (by omega)
      · by_cases hd2 : deficit A₂ = 0
        · rw [deficit_zero_weight_one hs A₂ hU2 hd2, mul_one]
          exact ih r₁ (by omega) A₁ hs hr1 hU1 (by omega)
        · have h1 : pConst ≤ hittingWeight s A₁ := deficit_le_one_weight_ge_p hs hr1 A₁ hU1 (by omega)
          have h2 : pConst ≤ hittingWeight s A₂ := deficit_le_one_weight_ge_p hs hr2 A₂ hU2 (by omega)
          nlinarith [pConst_pos]

end MatchingAndDeficitOne

/-! ### 2. Elementary Proof of `Lemma 7.4` (`lem:nu2`) Without Tutte–Berge -/

section NuLeTwo

/-- Type `C`: `G` has a vertex cover of size at most `2`. -/
def HasVertexCoverLeTwo {r : ℕ} (G : SimpleGraph (Fin r)) : Prop :=
  ∃ a b : Fin r, ∀ u v : Fin r, G.Adj u v → u = a ∨ u = b ∨ v = a ∨ v = b

/-- Type `T`: deleting one center `c` leaves a triangle `{t₁, t₂, t₃}` and isolated vertices. -/
def IsTypeT {r : ℕ} (G : SimpleGraph (Fin r)) : Prop :=
  ∃ c t₁ t₂ t₃ : Fin r,
    c ≠ t₁ ∧ c ≠ t₂ ∧ c ≠ t₃ ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
    G.Adj t₁ t₂ ∧ G.Adj t₁ t₃ ∧ G.Adj t₂ t₃ ∧
    ∀ u v : Fin r, G.Adj u v →
      u = c ∨ v = c ∨ (u ∈ ({t₁, t₂, t₃} : Finset (Fin r)) ∧ v ∈ ({t₁, t₂, t₃} : Finset (Fin r)))

private lemma nu2_caseB_typeT {r : ℕ} {G : SimpleGraph (Fin r)} (hno3 : ¬ HasMatching G 3)
    {VM I : Finset (Fin r)} (hI_def : I = Finset.univ \ VM) (hI_card : 2 ≤ I.card)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hI_nbr : ∀ x ∈ I, ∃ v ∈ VM, G.Adj x v)
    {p q p' q' w : Fin r}
    (hpq : G.Adj p q) (hp'q' : G.Adj p' q')
    (hpp' : p ≠ p') (hpq' : p ≠ q') (hqp' : q ≠ p') (hqq' : q ≠ q')
    (hVM_eq : ({p, q, p', q'} : Finset (Fin r)) = VM)
    (hq_no : ∀ x ∈ I, ¬ G.Adj x q)
    (hwI : w ∈ I) (hwp' : G.Adj w p') (hwq' : G.Adj w q')
    (hw_uniq : ∀ x ∈ I, (G.Adj x p' ∨ G.Adj x q') → x = w) :
    IsTypeT G := by
  have hw_d : w ≠ p ∧ w ≠ q ∧ w ≠ p' ∧ w ≠ q' := by
    have h : w ∉ VM := (mem_sdiff.mp (hI_def ▸ hwI)).2
    rw [← hVM_eq] at h; simp only [mem_insert, mem_singleton, not_or] at h; exact h
  have hI_sub : ∃ z ∈ I, z ≠ w := by
    have hpos : 0 < (I.erase w).card := by rw [card_erase_of_mem hwI]; omega
    obtain ⟨z, hz⟩ := card_pos.mp hpos
    exact ⟨z, (mem_erase.mp hz).2, (mem_erase.mp hz).1⟩
  obtain ⟨z, hzI, hzw⟩ := hI_sub
  have hz_d : z ≠ p ∧ z ≠ q ∧ z ≠ p' ∧ z ≠ q' := by
    have h : z ∉ VM := (mem_sdiff.mp (hI_def ▸ hzI)).2
    rw [← hVM_eq] at h; simp only [mem_insert, mem_singleton, not_or] at h; exact h
  have hzp : G.Adj z p := by
    obtain ⟨v, hv, hzv⟩ := hI_nbr z hzI
    rw [← hVM_eq] at hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hzv
    · exact (hq_no z hzI hzv).elim
    · exact (hzw (hw_uniq z hzI (Or.inl hzv))).elim
    · exact (hzw (hw_uniq z hzI (Or.inr hzv))).elim
  have hq_no_p' : ¬ G.Adj q p' := fun h =>
    hno3 (hasMatching_three_of_edges hzp.symm h hwq'.symm
      hpq.ne hpp' hz_d.2.1 hz_d.2.2.1
      hpq' hw_d.1.symm hz_d.2.2.2 hzw
      hqq' hw_d.2.1.symm hp'q'.ne hw_d.2.2.1.symm)
  have hq_no_q' : ¬ G.Adj q q' := fun h =>
    hno3 (hasMatching_three_of_edges hzp.symm h hwp'.symm
      hpq.ne hpq' hz_d.2.1 hz_d.2.2.2
      hpp' hw_d.1.symm hz_d.2.2.1 hzw
      hqp' hw_d.2.1.symm hp'q'.ne.symm hw_d.2.2.2.symm)
  have hmem_tri : ∀ u v : Fin r, G.Adj u v → u ≠ p → v ≠ p → u ∈ ({p', q', w} : Finset (Fin r)) := by
    intro u v huv hup hvp
    by_cases huI : u ∈ I
    · by_cases hvI : v ∈ I
      · exact (hI_indep u huI v hvI huv).elim
      · have hvVM : v ∈ ({p, q, p', q'} : Finset (Fin r)) := by
          rw [hVM_eq]; by_contra hv'; exact hvI (hI_def ▸ mem_sdiff.mpr ⟨mem_univ v, hv'⟩)
        simp only [mem_insert, mem_singleton] at hvVM
        rcases hvVM with rfl | rfl | rfl | rfl
        · exact (hvp rfl).elim
        · exact (hq_no u huI huv).elim
        · rw [hw_uniq u huI (Or.inl huv)]; simp
        · rw [hw_uniq u huI (Or.inr huv)]; simp
    · have huVM : u ∈ ({p, q, p', q'} : Finset (Fin r)) := by
        rw [hVM_eq]; by_contra hu'; exact huI (hI_def ▸ mem_sdiff.mpr ⟨mem_univ u, hu'⟩)
      simp only [mem_insert, mem_singleton] at huVM
      rcases huVM with rfl | rfl | rfl | rfl
      · exact (hup rfl).elim
      · by_cases hvI : v ∈ I
        · exact (hq_no v hvI huv.symm).elim
        · have hvVM : v ∈ VM := by
            by_contra hv'; exact hvI (hI_def ▸ mem_sdiff.mpr ⟨mem_univ v, hv'⟩)
          rw [← hVM_eq] at hvVM
          simp only [mem_insert, mem_singleton] at hvVM
          rcases hvVM with rfl | rfl | rfl | rfl
          · exact (hvp rfl).elim
          · exact (huv.ne rfl).elim
          · exact (hq_no_p' huv).elim
          · exact (hq_no_q' huv).elim
      · simp
      · simp
  refine ⟨p, p', q', w, hpp', hpq', hw_d.1.symm, hp'q'.ne, hw_d.2.2.1.symm, hw_d.2.2.2.symm,
          hp'q', hwp'.symm, hwq'.symm, fun x y hxy => ?_⟩
  by_cases hxp : x = p
  · exact Or.inl hxp
  by_cases hyp : y = p
  · exact Or.inr (Or.inl hyp)
  exact Or.inr (Or.inr ⟨hmem_tri x y hxy hxp hyp, hmem_tri y x hxy.symm hyp hxp⟩)

private lemma nu2_caseC_finish {r : ℕ} {G : SimpleGraph (Fin r)}
    {VM I : Finset (Fin r)} (hI_def : I = Finset.univ \ VM)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    {c r₁ r₂ r₃ : Fin r}
    (hc1 : c ≠ r₁) (hc2 : c ≠ r₂) (hc3 : c ≠ r₃)
    (h12' : r₁ ≠ r₂) (h13' : r₁ ≠ r₃) (h23' : r₂ ≠ r₃)
    (hadj12 : G.Adj r₁ r₂) (hadj23 : G.Adj r₂ r₃)
    (hVMeq : ({c, r₁, r₂, r₃} : Finset (Fin r)) = VM)
    (hnoI : ∀ x ∈ I, ¬ G.Adj x r₁ ∧ ¬ G.Adj x r₂ ∧ ¬ G.Adj x r₃) :
    HasVertexCoverLeTwo G ∨ IsTypeT G := by
  have h1 : ∀ u v : Fin r, G.Adj u v → u ≠ c → v ≠ c → u ∈ ({r₁, r₂, r₃} : Finset (Fin r)) := by
    intro u v huv huc hvc
    by_cases huI : u ∈ I
    · by_cases hvI : v ∈ I
      · exact (hI_indep u huI v hvI huv).elim
      · have hvVM : v ∈ ({c, r₁, r₂, r₃} : Finset (Fin r)) := by
          rw [hVMeq]; by_contra hv'; exact hvI (hI_def ▸ mem_sdiff.mpr ⟨mem_univ v, hv'⟩)
        simp only [mem_insert, mem_singleton] at hvVM
        rcases hvVM with rfl | rfl | rfl | rfl
        · exact (hvc rfl).elim
        · exact ((hnoI u huI).1 huv).elim
        · exact ((hnoI u huI).2.1 huv).elim
        · exact ((hnoI u huI).2.2 huv).elim
    · have huVM : u ∈ ({c, r₁, r₂, r₃} : Finset (Fin r)) := by
        rw [hVMeq]; by_contra hu'; exact huI (hI_def ▸ mem_sdiff.mpr ⟨mem_univ u, hu'⟩)
      simp only [mem_insert, mem_singleton] at huVM
      rcases huVM with rfl | rfl | rfl | rfl
      · exact (huc rfl).elim
      · simp
      · simp
      · simp
  by_cases h13 : G.Adj r₁ r₃
  · refine Or.inr ⟨c, r₁, r₂, r₃, hc1, hc2, hc3, h12', h13', h23', hadj12, h13, hadj23, fun x y hxy => ?_⟩
    by_cases hx : x = c
    · exact Or.inl hx
    by_cases hy : y = c
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr ⟨h1 x y hxy hx hy, h1 y x hxy.symm hy hx⟩)
  · refine Or.inl ⟨c, r₂, fun x y hxy => ?_⟩
    by_cases hx : x = c
    · exact Or.inl hx
    by_cases hy : y = c
    · exact Or.inr (Or.inr (Or.inl hy))
    have hx3 := h1 x y hxy hx hy
    have hy3 := h1 y x hxy.symm hy hx
    simp only [mem_insert, mem_singleton] at hx3 hy3
    rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
    · exact (hxy.ne rfl).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact (h13 hxy).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact (h13 hxy.symm).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact (hxy.ne rfl).elim

private lemma nu2_caseC_typeCT {r : ℕ} {G : SimpleGraph (Fin r)} (hno3 : ¬ HasMatching G 3)
    {VM I : Finset (Fin r)} (hI_def : I = Finset.univ \ VM) (hI_card : 2 ≤ I.card)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hI_nbr : ∀ x ∈ I, ∃ v ∈ VM, G.Adj x v)
    {p₁ q₁ p₂ q₂ : Fin r}
    (he1' : G.Adj p₁ q₁) (he2' : G.Adj p₂ q₂)
    (h12 : p₁ ≠ p₂) (h14 : p₁ ≠ q₂) (h23 : q₁ ≠ p₂) (h24 : q₁ ≠ q₂)
    (hVM_eq : ({p₁, q₁, p₂, q₂} : Finset (Fin r)) = VM)
    (hq1 : ∀ x ∈ I, ¬ G.Adj x q₁) (hq2 : ∀ x ∈ I, ¬ G.Adj x q₂) :
    HasVertexCoverLeTwo G ∨ IsTypeT G := by
  by_cases hqq : G.Adj q₁ q₂
  · have hno_cross : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → G.Adj x p₁ → ¬ G.Adj y p₂ := by
      intro x hxI y hyI hxy hxp1 hyp2
      have hx : x ≠ p₁ ∧ x ≠ q₁ ∧ x ≠ p₂ ∧ x ≠ q₂ := by
        have h : x ∉ VM := (mem_sdiff.mp (hI_def ▸ hxI)).2
        rw [← hVM_eq] at h; simp only [mem_insert, mem_singleton, not_or] at h; exact h
      have hy : y ≠ p₁ ∧ y ≠ q₁ ∧ y ≠ p₂ ∧ y ≠ q₂ := by
        have h : y ∉ VM := (mem_sdiff.mp (hI_def ▸ hyI)).2
        rw [← hVM_eq] at h; simp only [mem_insert, mem_singleton, not_or] at h; exact h
      exact hno3 (hasMatching_three_of_edges hxp1.symm hyp2.symm hqq
        h12 hy.1.symm hx.2.2.1 hxy
        he1'.ne h14 hx.2.1 hx.2.2.2
        h23.symm he2'.ne hy.2.1 hy.2.2.2)
    have hI_p12 : ∀ x ∈ I, G.Adj x p₁ ∨ G.Adj x p₂ := by
      intro x hxI
      obtain ⟨v, hv, hxv⟩ := hI_nbr x hxI
      rw [← hVM_eq] at hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl hxv
      · exact (hq1 x hxI hxv).elim
      · exact Or.inr hxv
      · exact (hq2 x hxI hxv).elim
    have heither_empty : (∀ x ∈ I, ¬ G.Adj x p₂) ∨ (∀ x ∈ I, ¬ G.Adj x p₁) := by
      by_cases h2 : ∀ x ∈ I, ¬ G.Adj x p₂
      · exact Or.inl h2
      push Not at h2; obtain ⟨y, hyI, hyp2⟩ := h2
      right; intro x hxI hxp1
      by_cases hxy : x = y
      · subst hxy
        have hpos : 0 < (I.erase x).card := by rw [card_erase_of_mem hxI]; omega
        obtain ⟨z, hz⟩ := card_pos.mp hpos
        have hzI : z ∈ I := (mem_erase.mp hz).2
        have hzx : z ≠ x := (mem_erase.mp hz).1
        rcases hI_p12 z hzI with hzp1 | hzp2
        · exact hno_cross z hzI x hxI hzx hzp1 hyp2
        · exact hno_cross x hxI z hzI hzx.symm hxp1 hzp2
      · exact hno_cross x hxI y hyI hxy hxp1 hyp2
    rcases heither_empty with hno_p2 | hno_p1
    · exact nu2_caseC_finish hI_def hI_indep he1'.ne h14 h12 h24 h23 he2'.ne.symm hqq he2'.symm
        (by rw [← hVM_eq]; ext z; simp only [mem_insert, mem_singleton]; tauto)
        (fun x hxI => ⟨hq1 x hxI, hq2 x hxI, hno_p2 x hxI⟩)
    · exact nu2_caseC_finish hI_def hI_indep he2'.ne h23.symm h12.symm h24.symm h14.symm he1'.ne.symm hqq.symm he1'.symm
        (by rw [← hVM_eq]; ext z; simp only [mem_insert, mem_singleton]; tauto)
        (fun x hxI => ⟨hq2 x hxI, hq1 x hxI, hno_p1 x hxI⟩)
  · refine Or.inl ⟨p₁, p₂, fun x y hxy => ?_⟩
    by_contra hnot; push Not at hnot
    have hmem_bad : ∀ z : Fin r, z ≠ p₁ → z ≠ p₂ → z ∈ I ∨ z = q₁ ∨ z = q₂ := by
      intro z hz1 hz2
      by_cases hzI : z ∈ I
      · exact Or.inl hzI
      · have hzVM : z ∈ ({p₁, q₁, p₂, q₂} : Finset (Fin r)) := by
          rw [hVM_eq]; by_contra hz'; exact hzI (hI_def ▸ mem_sdiff.mpr ⟨mem_univ z, hz'⟩)
        simp only [mem_insert, mem_singleton] at hzVM
        rcases hzVM with rfl | rfl | rfl | rfl
        · exact (hz1 rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact (hz2 rfl).elim
        · exact Or.inr (Or.inr rfl)
    rcases hmem_bad x hnot.1 hnot.2.1 with hxI | rfl | rfl <;>
      rcases hmem_bad y hnot.2.2.1 hnot.2.2.2 with hyI | rfl | rfl
    · exact hI_indep x hxI y hyI hxy
    · exact hq1 x hxI hxy
    · exact hq2 x hxI hxy
    · exact hq1 y hyI hxy.symm
    · exact hxy.ne rfl
    · exact hqq hxy
    · exact hq2 y hyI hxy.symm
    · exact hqq hxy.symm
    · exact hxy.ne rfl

private lemma f4_s12 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({b, a, c, d} : Finset α) = {a, b, c, d} := insert_comm b a {c, d}

private lemma f4_s34 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, d, c} : Finset α) = {a, b, c, d} := by rw [pair_comm d c]

private lemma f4_s12_34 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({b, a, d, c} : Finset α) = {a, b, c, d} := by rw [f4_s12, f4_s34]

private lemma f4_swap {α : Type*} [DecidableEq α] (a b c d : α) :
    ({c, d, a, b} : Finset α) = {a, b, c, d} := by
  ext z; simp only [mem_insert, mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
         fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩

private lemma f4_swap_s12 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({d, c, a, b} : Finset α) = {a, b, c, d} := by rw [f4_s12, f4_swap]

/-- **Elementary Proof of Lemma 7.4 (`arXiv:2612.00371v1` `lem:nu2`, zero Tutte–Berge):**
    Every connected graph `G` on `Fin r` with `ν(G) ≤ 2` satisfies Type `C`, Type `T`, or `r ≤ 5`. -/
theorem connected_nu_le_two_trichotomy {r : ℕ} (G : SimpleGraph (Fin r))
    (hconn : G.Connected) (hno3 : ¬ HasMatching G 3) :
    HasVertexCoverLeTwo G ∨ IsTypeT G ∨ r ≤ 5 := by
  by_cases hr5 : r ≤ 5
  · exact Or.inr (Or.inr hr5)
  have hr6 : 6 ≤ r := by omega
  by_cases hM2 : HasMatching G 2
  · obtain ⟨u, v, hadj, hu, hv, huv⟩ := hM2
    let a₁ := u 0; let b₁ := v 0; let a₂ := u 1; let b₂ := v 1
    have he1 : G.Adj a₁ b₁ := hadj 0
    have he2 : G.Adj a₂ b₂ := hadj 1
    have ha12 : a₁ ≠ a₂ := fun h => by have := hu h; exact absurd this (by decide)
    have hb12 : b₁ ≠ b₂ := fun h => by have := hv h; exact absurd this (by decide)
    have ha1b1 : a₁ ≠ b₁ := huv 0 0; have ha1b2 : a₁ ≠ b₂ := huv 0 1
    have ha2b1 : a₂ ≠ b₁ := huv 1 0; have ha2b2 : a₂ ≠ b₂ := huv 1 1
    let VM : Finset (Fin r) := {a₁, b₁, a₂, b₂}
    let I : Finset (Fin r) := Finset.univ \ VM
    have hVM_card : VM.card = 4 := by
      rw [card_insert_of_notMem (by simp [ha1b1, ha12, ha1b2]),
          card_insert_of_notMem (by simp [ha2b1.symm, hb12]), card_pair ha2b2]
    have hI_card : 2 ≤ I.card := by
      have := card_sdiff_add_card_eq_card (subset_univ VM)
      simp only [card_univ, Fintype.card_fin, hVM_card] at this
      change I.card + 4 = r at this; omega
    have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hx' : x ∉ VM := (mem_sdiff.mp hx).2
      have hy' : y ∉ VM := (mem_sdiff.mp hy).2
      simp only [VM, mem_insert, mem_singleton, not_or] at hx' hy'
      exact hno3 (hasMatching_three_of_edges he1 he2 hxy
        ha12 ha1b2 ha2b1.symm hb12
        (Ne.symm hx'.1) (Ne.symm hy'.1) (Ne.symm hx'.2.1) (Ne.symm hy'.2.1)
        (Ne.symm hx'.2.2.1) (Ne.symm hy'.2.2.1) (Ne.symm hx'.2.2.2) (Ne.symm hy'.2.2.2))
    have hI_nbr : ∀ x ∈ I, ∃ w ∈ VM, G.Adj x w := by
      intro x hx
      have hx' : x ∉ VM := (mem_sdiff.mp hx).2
      have hxa1 : x ≠ a₁ := fun h => hx' (h ▸ by simp [VM])
      obtain ⟨p⟩ := hconn x a₁
      obtain ⟨y, hxy⟩ := walk_first_adj p hxa1
      by_cases hy : y ∈ VM
      · exact ⟨y, hy, hxy⟩
      · exact (hI_indep x hx y (mem_sdiff.mpr ⟨mem_univ y, hy⟩) hxy).elim
    have hdich : ∀ (p q p' q' : Fin r), G.Adj p q → G.Adj p' q' →
        p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' →
        (∀ x ∈ I, x ≠ p ∧ x ≠ q ∧ x ≠ p' ∧ x ≠ q') →
        ((∀ x ∈ I, ¬ G.Adj x p) ∨ (∀ x ∈ I, ¬ G.Adj x q)) ∨
        (∃ w ∈ I, G.Adj w p ∧ G.Adj w q ∧ ∀ x ∈ I, (G.Adj x p ∨ G.Adj x q) → x = w) := by
      intro p q p' q' hpq hp'q' h1 h2 h3 h4 hI_disj
      by_cases hp : ∀ x ∈ I, ¬ G.Adj x p
      · exact Or.inl (Or.inl hp)
      by_cases hq : ∀ x ∈ I, ¬ G.Adj x q
      · exact Or.inl (Or.inr hq)
      push Not at hp hq
      obtain ⟨x, hxI, hxp⟩ := hp; obtain ⟨y, hyI, hyq⟩ := hq
      have hxy : x = y := by
        by_contra hne
        have hx := hI_disj x hxI; have hy := hI_disj y hyI
        exact hno3 (hasMatching_three_of_edges hp'q' hxp.symm hyq.symm
          h1.symm hx.2.2.1.symm h2.symm hx.2.2.2.symm
          h3.symm hy.2.2.1.symm h4.symm hy.2.2.2.symm
          hpq.ne hy.1.symm hx.2.1 hne)
      subst hxy
      refine Or.inr ⟨x, hxI, hxp, hyq, fun z hzI hzp_or_q => ?_⟩
      by_contra hzx
      have hx := hI_disj x hxI; have hz := hI_disj z hzI
      rcases hzp_or_q with hzp | hzq
      · exact hno3 (hasMatching_three_of_edges hp'q' hzp.symm hyq.symm
          h1.symm hz.2.2.1.symm h2.symm hz.2.2.2.symm
          h3.symm hx.2.2.1.symm h4.symm hx.2.2.2.symm
          hpq.ne hx.1.symm hz.2.1 hzx)
      · exact hno3 (hasMatching_three_of_edges hp'q' hxp.symm hzq.symm
          h1.symm hx.2.2.1.symm h2.symm hx.2.2.2.symm
          h3.symm hz.2.2.1.symm h4.symm hz.2.2.2.symm
          hpq.ne hz.1.symm hx.2.1 (Ne.symm hzx))
    have hI_disj1 : ∀ x ∈ I, x ≠ a₁ ∧ x ≠ b₁ ∧ x ≠ a₂ ∧ x ≠ b₂ := fun x hx => by
      have h := (mem_sdiff.mp hx).2; simp only [VM, mem_insert, mem_singleton, not_or] at h; exact h
    have hI_disj2 : ∀ x ∈ I, x ≠ a₂ ∧ x ≠ b₂ ∧ x ≠ a₁ ∧ x ≠ b₁ := fun x hx => by
      have h := hI_disj1 x hx; exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
    have hd1 := hdich a₁ b₁ a₂ b₂ he1 he2 ha12 ha1b2 ha2b1.symm hb12 hI_disj1
    have hd2 := hdich a₂ b₂ a₁ b₁ he2 he1 ha12.symm ha2b1 ha1b2.symm hb12.symm hI_disj2
    rcases hd1 with (ha1_no | hb1_no) | ⟨w₁, hw1I, hw1a1, hw1b1, hw1u⟩
    · rcases hd2 with (ha2_no | hb2_no) | ⟨w₂, hw2I, hw2a2, hw2b2, hw2u⟩
      · rcases nu2_caseC_typeCT hno3 rfl hI_card hI_indep hI_nbr he1.symm he2.symm hb12 ha2b1.symm ha1b2 ha12
          (f4_s12_34 a₁ b₁ a₂ b₂) ha1_no ha2_no with hC | hT
        · exact Or.inl hC
        · exact Or.inr (Or.inl hT)
      · rcases nu2_caseC_typeCT hno3 rfl hI_card hI_indep hI_nbr he1.symm he2 ha2b1.symm hb12 ha12 ha1b2
          (f4_s12 a₁ b₁ a₂ b₂) ha1_no hb2_no with hC | hT
        · exact Or.inl hC
        · exact Or.inr (Or.inl hT)
      · exact Or.inr (Or.inl (nu2_caseB_typeT hno3 rfl hI_card hI_indep hI_nbr he1.symm he2 ha2b1.symm hb12 ha12 ha1b2
          (f4_s12 a₁ b₁ a₂ b₂) ha1_no hw2I hw2a2 hw2b2 hw2u))
    · rcases hd2 with (ha2_no | hb2_no) | ⟨w₂, hw2I, hw2a2, hw2b2, hw2u⟩
      · rcases nu2_caseC_typeCT hno3 rfl hI_card hI_indep hI_nbr he1 he2.symm ha1b2 ha12 hb12 ha2b1.symm
          (f4_s34 a₁ b₁ a₂ b₂) hb1_no ha2_no with hC | hT
        · exact Or.inl hC
        · exact Or.inr (Or.inl hT)
      · rcases nu2_caseC_typeCT hno3 rfl hI_card hI_indep hI_nbr he1 he2 ha12 ha1b2 ha2b1.symm hb12
          rfl hb1_no hb2_no with hC | hT
        · exact Or.inl hC
        · exact Or.inr (Or.inl hT)
      · exact Or.inr (Or.inl (nu2_caseB_typeT hno3 rfl hI_card hI_indep hI_nbr he1 he2 ha12 ha1b2 ha2b1.symm hb12
          rfl hb1_no hw2I hw2a2 hw2b2 hw2u))
    · rcases hd2 with (ha2_no | hb2_no) | ⟨w₂, hw2I, hw2a2, hw2b2, hw2u⟩
      · exact Or.inr (Or.inl (nu2_caseB_typeT hno3 rfl hI_card hI_indep hI_nbr he2.symm he1 ha1b2.symm hb12.symm ha12.symm ha2b1
          (f4_swap_s12 a₁ b₁ a₂ b₂) ha2_no hw1I hw1a1 hw1b1 hw1u))
      · exact Or.inr (Or.inl (nu2_caseB_typeT hno3 rfl hI_card hI_indep hI_nbr he2 he1 ha12.symm ha2b1 ha1b2.symm hb12.symm
          (f4_swap a₁ b₁ a₂ b₂) hb2_no hw1I hw1a1 hw1b1 hw1u))
      · exfalso
        by_cases hw12 : w₁ = w₂
        · subst hw12
          have hpos : 0 < (I.erase w₁).card := by rw [card_erase_of_mem hw1I]; omega
          obtain ⟨z, hz⟩ := card_pos.mp hpos
          have hzI : z ∈ I := (mem_erase.mp hz).2
          have hzw : z ≠ w₁ := (mem_erase.mp hz).1
          obtain ⟨v0, hv0, hzv⟩ := hI_nbr z hzI
          simp only [VM, mem_insert, mem_singleton] at hv0
          rcases hv0 with rfl | rfl | rfl | rfl
          · exact hzw (hw1u z hzI (Or.inl hzv))
          · exact hzw (hw1u z hzI (Or.inr hzv))
          · exact hzw (hw2u z hzI (Or.inl hzv))
          · exact hzw (hw2u z hzI (Or.inr hzv))
        · let S1 : Finset (Fin r) := {a₁, b₁, w₁}
          have hw1d := hI_disj1 w₁ hw1I; have hw2d := hI_disj1 w₂ hw2I
          have ha2not : a₂ ∉ S1 := by simp [S1, ha12.symm, ha2b1, hw1d.2.2.1.symm]
          obtain ⟨p⟩ := hconn a₂ a₁
          obtain ⟨x, y, hxnot, hyin, hxy⟩ := walk_enter_finset p ha2not (by simp [S1])
          simp only [S1, mem_insert, mem_singleton] at hyin
          have hx_not_I : x ∉ I := by
            intro hxI
            rcases hyin with rfl | rfl | rfl
            · have := hw1u x hxI (Or.inl hxy); subst this; exact hxnot (by simp [S1])
            · have := hw1u x hxI (Or.inr hxy); subst this; exact hxnot (by simp [S1])
            · exact hI_indep x hxI y hw1I hxy
          have hxVM : x ∈ VM := by by_contra h; exact hx_not_I (mem_sdiff.mpr ⟨mem_univ x, h⟩)
          simp only [VM, mem_insert, mem_singleton] at hxVM
          have hx2 : x = a₂ ∨ x = b₂ := by
            rcases hxVM with rfl | rfl | rfl | rfl
            · exact (hxnot (by simp [S1])).elim
            · exact (hxnot (by simp [S1])).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hy1 : y = a₁ ∨ y = b₁ := by
            rcases hyin with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rcases hx2 with rfl | rfl
              · exact (hw12 (hw2u y hw1I (Or.inl hxy.symm))).elim
              · exact (hw12 (hw2u y hw1I (Or.inr hxy.symm))).elim
          rcases hx2 with rfl | rfl <;> rcases hy1 with rfl | rfl
          · exact hno3 (hasMatching_three_of_edges hxy.symm hw1b1.symm hw2b2.symm
              ha1b1 hw1d.1.symm ha2b1 hw1d.2.2.1.symm
              ha1b2 hw2d.1.symm ha2b2 hw2d.2.2.1.symm
              hb12 hw2d.2.1.symm hw1d.2.2.2 hw12)
          · exact hno3 (hasMatching_three_of_edges hxy.symm hw1a1.symm hw2b2.symm
              ha1b1.symm hw1d.2.1.symm ha12.symm hw1d.2.2.1.symm
              hb12 hw2d.2.1.symm ha2b2 hw2d.2.2.1.symm
              ha1b2 hw2d.1.symm hw1d.2.2.2 hw12)
          · exact hno3 (hasMatching_three_of_edges hxy.symm hw1b1.symm hw2a2.symm
              ha1b1 hw1d.1.symm hb12.symm hw1d.2.2.2.symm
              ha12 hw2d.1.symm ha2b2.symm hw2d.2.2.2.symm
              ha2b1.symm hw2d.2.1.symm hw1d.2.2.1 hw12)
          · exact hno3 (hasMatching_three_of_edges hxy.symm hw1a1.symm hw2a2.symm
              ha1b1.symm hw1d.2.1.symm ha1b2.symm hw1d.2.2.2.symm
              ha2b1.symm hw2d.2.1.symm ha2b2.symm hw2d.2.2.2.symm
              ha12 hw2d.1.symm hw1d.2.2.1 hw12)
  · rcases connected_nu_le_one_star_or_triangle (by omega) G hconn hM2 with ⟨c, hc⟩ | hr3
    · exact Or.inl ⟨c, c, fun u v h => by rcases hc u v h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl))]⟩
    · omega

end NuLeTwo

end BipartiteChoice
