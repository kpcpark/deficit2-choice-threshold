import FiniteTNormalize
import FiniteTGeometryRows
namespace XILONAI.FiniteT
open Finset BipartiteChoice XILONAI.LeeBridge XILONAI.WeightedExtension
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

section
theorem cover_card_le_target {r : ℕ} (S : Finset (Finset (Fin r))) (J : Finset (Fin r))
    (P : Finset (Finset (Fin r))) (hp : P ∈ fastCovers S J) :
    P.card≤J.card := by
  classical
  rw [fastCovers,mem_filter] at hp
  have hex (Q : P) : ∃ i : Fin r, i∈J ∧ i∈Q.val ∧ ∀ R∈P, R≠Q.val → i∉R := by
    have H := hp.2.2 Q Q.property
    unfold Covers at H
    rw [Finset.subset_iff] at H
    push Not at H
    obtain ⟨i,hi,hn⟩ := H
    obtain ⟨R,hR,hm⟩ := mem_biUnion.mp (hp.2.1 hi)
    have E : R=Q.val := by
      by_contra NE
      exact hn (mem_biUnion.mpr ⟨R,mem_erase.mpr ⟨NE,hR⟩,hm⟩)
    refine ⟨i,hi,E ▸ hm,?_⟩
    exact fun R hR hne hRi => hn (mem_biUnion.mpr ⟨R,mem_erase.mpr ⟨hne,hR⟩,hRi⟩)
  choose f hf using hex
  let g : P → J := fun Q => ⟨f Q,(hf Q).1⟩
  have hg : Function.Injective g := by
    intro Q R h
    by_contra ne
    have e : f Q = f R := congrArg Subtype.val h
    exact (hf Q).2.2 R R.property (fun e => ne ((Subtype.ext e).symm)) (e.symm ▸ (hf R).2.1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

def fastCoversCard {r : ℕ} (S : Finset (Finset (Fin r))) (J : Finset (Fin r)) (n : ℕ) :
    Finset (Finset (Finset (Fin r))) :=
  (S.powersetCard n).filter (fun P => Covers P J ∧ ∀ Q ∈ P, ¬ Covers (P.erase Q) J)

theorem mem_fastCoversCard {r : ℕ} (S : Finset (Finset (Fin r))) (J : Finset (Fin r))
    (n : ℕ) (P : Finset (Finset (Fin r))) :
    P ∈ fastCoversCard S J n ↔ P ∈ fastCovers S J ∧ P.card = n := by
  simp only [fastCoversCard, fastCovers, mem_filter, mem_powersetCard, mem_powerset]
  tauto

set_option maxHeartbeats 0
set_option maxRecDepth 100000


private theorem tcover_card0 :
    (listCoverSets allCoverTerms).filter (fun P => P.card = 0) =
      fastCoversCard suppT univ 0 := by decide +kernel

private theorem tcover_card1 :
    (listCoverSets allCoverTerms).filter (fun P => P.card = 1) =
      fastCoversCard suppT univ 1 := by decide +kernel

private theorem tcover_card2 :
    (listCoverSets allCoverTerms).filter (fun P => P.card = 2) =
      fastCoversCard suppT univ 2 := by decide +kernel

private theorem tcover_card3 :
    (listCoverSets allCoverTerms).filter (fun P => P.card = 3) =
      fastCoversCard suppT univ 3 := by decide +kernel

private theorem tcover_card4 :
    (listCoverSets allCoverTerms).filter (fun P => P.card = 4) =
      fastCoversCard suppT univ 4 := by decide +kernel

private theorem tcover_shards (n : ℕ) (hn : n ≤ 4) :
    (listCoverSets allCoverTerms).filter (fun P => P.card = n) =
      fastCoversCard suppT univ n := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact tcover_card0
  · exact tcover_card1
  · exact tcover_card2
  · exact tcover_card3
  · exact tcover_card4

private theorem tcover_list_bound (P : Finset (Finset (Fin 4)))
    (hP : P ∈ listCoverSets allCoverTerms) : P.card ≤ 4 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP)
  have ht4 := (show ∀ l ∈ allCoverTerms, l.length ≤ 4 by decide +kernel) t ht
  exact Nat.le_trans (List.toFinset_card_le (t.map unmask)) (by simpa only [List.length_map] using ht4)

theorem allCoverTerms_card_structural :
    listCoverSets allCoverTerms = minimalCovers suppT univ := by
  rw [← fastCovers_eq]
  ext P
  constructor
  · intro hP
    have H := tcover_shards P.card (tcover_list_bound P hP)
    have h : P ∈ (listCoverSets allCoverTerms).filter (fun Q => Q.card = P.card) :=
      mem_filter.mpr ⟨hP,rfl⟩
    rw [H] at h
    exact (mem_fastCoversCard _ _ _ _).mp h |>.1
  · intro hP
    have hcard := cover_card_le_target suppT univ P hP
    have hb : P.card ≤ 4 := by simpa using hcard
    have h := (mem_fastCoversCard _ _ _ _).mpr ⟨hP,rfl⟩
    rw [← tcover_shards P.card hb] at h
    exact (mem_filter.mp h).1

end

def coreArray (u : ℕ → ℕ) : Array ℕ :=
  #[0,u 1,u 2,u 3,u 4,u 5,u 6,0,u 8,u 9,u 10,u 11,u 12,u 13,u 14,0]

private theorem allTerms_props :
    (allCoverTerms.map (coverOf unmask)).Nodup ∧
    ∀ t∈allCoverTerms, (t.map unmask).Nodup ∧ t.length≤4 ∧
      ∀ k∈t, k∈[1,2,3,4,5,6,8,9,10,11,12,13,14] := by decide +kernel

theorem four_core_scaled (F : Fin 4 → Finset α) (s : ℕ) (hs : 0<s)
    (ht : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2)) :
    combinatorialWeight s F*(s:ℝ)^4 = (evalTerms s 4 (coreArray (atoms F)) allCoverTerms:ℝ) := by
  rw [← typeT_v_eq_weight F ht]
  exact eval_scaled_psi unmask s 4 hs _ allCoverTerms suppT univ allCoverTerms_card_structural
    allTerms_props.1 (fun t h => (allTerms_props.2 t h).1)
    (fun t h => (allTerms_props.2 t h).2.1) (supportMass s F) (by
      intro t ht k hk
      have K := (allTerms_props.2 t ht).2.2 k hk
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at K
      rcases K with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

def decode3 (m : ℕ) : Finset (Fin 3) := univ.filter fun i => m.testBit i.val
def supp3 : Finset (Finset (Fin 3)) := (List.range 7 |>.drop 1 |>.map decode3).toFinset
def trimCore (F : Fin 4 → Finset α) : Fin 3 → Finset α := fun i => F ⟨i.val,by omega⟩

private theorem tri_list_exact :
    (triCoverTerms.map (coverOf decode3)).toFinset = minimalCovers supp3 univ := by
  rw [← fastCovers_eq]
  decide +kernel

private theorem triTerms_props :
    (triCoverTerms.map (coverOf decode3)).Nodup ∧
    ∀ t∈triCoverTerms, (t.map decode3).Nodup ∧ t.length≤3 ∧ ∀ k∈t,k∈[1,2,3,4,5,6] := by
  decide +kernel

theorem three_core_scaled_raw (D : Fin 3 → Finset α) (s : ℕ) (hs : 0<s)
    (ht : ∀ x : α, ¬ (x∈D 0 ∧ x∈D 1 ∧ x∈D 2)) :
    let cnt := fun k => (supportClass D (decode3 k)).card
    combinatorialWeight s D*(s:ℝ)^3 =
      (evalTerms s 3 #[0,cnt 1,cnt 2,cnt 3,cnt 4,cnt 5,cnt 6] triCoverTerms:ℝ) := by
  intro cnt
  have H : positiveSupports D⊆supp3 := by
    intro Q hQ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
    obtain ⟨i,hi⟩ := (mem_palette D).1 hx
    have HN : (colorSupport D x).Nonempty := ⟨i,(mem_colorSupport D x i).2 hi⟩
    have HT : ¬ ((0:Fin 3)∈colorSupport D x ∧ 1∈colorSupport D x ∧ 2∈colorSupport D x) :=
      fun h => ht x ⟨(mem_colorSupport D x 0).1 h.1,(mem_colorSupport D x 1).1 h.2.1,
        (mem_colorSupport D x 2).1 h.2.2⟩
    have check : ∀ Q : Finset (Fin 3), Q.Nonempty →
        ¬ ((0:Fin 3)∈Q ∧ 1∈Q ∧ 2∈Q) → Q∈supp3 := by decide +kernel
    exact check _ HN HT
  rw [← lee_psi_eq_weight D supp3 H]
  exact eval_scaled_psi decode3 s 3 hs _ triCoverTerms supp3 univ tri_list_exact
    triTerms_props.1 (fun t h => (triTerms_props.2 t h).1)
    (fun t h => (triTerms_props.2 t h).2.1) (supportMass s D) (by
      intro t ht k hk
      have K := (triTerms_props.2 t ht).2.2 k hk
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at K
      rcases K with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

#print axioms four_core_scaled
#print axioms three_core_scaled_raw
end XILONAI.FiniteT
