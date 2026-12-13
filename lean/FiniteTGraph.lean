import FiniteTCentered
import BipartiteChoice.TypeT
namespace XILONAI.FiniteT
open Finset BipartiteChoice XILONAI.LeeBridge XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem weight_from_hits_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → Finset α) (G : κ → Finset α) (s : ℕ)
    (hh : ∀ T, Hits F T ↔ Hits G T) :
    combinatorialWeight s F = combinatorialWeight s G := by
  classical
  unfold combinatorialWeight
  congr 1
  ext T
  simp only [mem_minimalUniverse,minHit_iff_no_proper,hh]

/-- Structural reindexing after the decomposition into a center, a triangle and
leaves (Allagan et al., §7; graph vocabulary from Lee's formalization). -/
theorem finite_type_T_graph_weight {r s : ℕ} (F : Fin r → Finset α)
    (hs : s=6 ∨ s=7 ∨ s=8) (hr : 5≤r) (hrs : r≤s+2)
    (hU : IsUniform s F) (hconn : (intersectionGraph F).Connected)
    (hdef : deficit F≤2) (hT : IsTypeT (intersectionGraph F)) :
    (XILONAI.Energy.canonical s:ℝ) < combinatorialWeight s F * (s:ℝ)^s := by
  classical
  obtain ⟨c,t₁,t₂,t₃,hc1,hc2,hc3,h12,h13,h23,ha12,ha13,ha23,hedge⟩ := hT
  let core : Finset (Fin r) := {c,t₁,t₂,t₃}
  let leaves : Finset (Fin r) := univ \ core
  have hc : core.card=4 := by simp [core,hc1,hc2,hc3,h12,h13,h23]
  have hl : leaves.card=r-4 := by simp [leaves,card_sdiff,hc]
  have outside (l : leaves) : l.val≠c ∧ l.val≠t₁ ∧ l.val≠t₂ ∧ l.val≠t₃ := by
    simpa [leaves,core] using (mem_sdiff.mp l.property).2
  have only_center (l : leaves) (v : Fin r) (ha : (intersectionGraph F).Adj l.val v) : v=c := by
    rcases hedge l.val v ha with h|h|⟨h,_⟩
    · exact ((outside l).1 h).elim
    · exact h
    · simp only [mem_insert,mem_singleton] at h
      rcases h with h|h|h
      · exact ((outside l).2.1 h).elim
      · exact ((outside l).2.2.1 h).elim
      · exact ((outside l).2.2.2 h).elim
  let e : Fin (r-4) ≃ leaves := Finset.equivFinOfCardEq hl |>.symm
  let B : Fin (r-4) → Finset α := fun i => F (e i).val
  let t : Fin 3 → Fin r := ![t₁,t₂,t₃]
  let D := F ∘ t
  let A := F c
  have tnc (j : Fin 3) : t j ≠ c := by
    fin_cases j <;> simp [t,hc1.symm,hc2.symm,hc3.symm]
  have lnt (l : leaves) (j : Fin 3) : l.val≠t j := by
    fin_cases j
    · exact (outside l).2.1
    · exact (outside l).2.2.1
    · exact (outside l).2.2.2
  have hB : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    by_contra hn
    have ne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    exact (outside (e j)).1 (only_center (e i) (e j).val
      ⟨ne,Finset.not_disjoint_iff_nonempty_inter.mp hn⟩)
  have hBD : Disjoint (palette B) (palette D) := by
    apply disjoint_left.mpr
    intro x hbx hdx
    obtain ⟨i,hi⟩ := (mem_palette B).1 hbx
    obtain ⟨j,hj⟩ := (mem_palette D).1 hdx
    exact tnc j (only_center (e i) (t j) ⟨lnt (e i) j,⟨x,mem_inter.mpr ⟨hi,hj⟩⟩⟩)
  have hhit (T : Finset α) : Hits (centeredFamily B D A) T ↔ Hits F T := by
    constructor
    · intro H j
      by_cases hj : j∈core
      · simp only [core,mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl|rfl|rfl
        · exact H (.inr (.inr ()))
        · exact H (.inr (.inl 0))
        · exact H (.inr (.inl 1))
        · exact H (.inr (.inl 2))
      · let l : leaves := ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩⟩
        have K := H (.inl (e.symm l))
        change Meet T (F (e (e.symm l)).val) at K
        rwa [Equiv.apply_symm_apply] at K
    · intro H
      rintro (i|(j|u))
      · exact H (e i).val
      · exact H (t j)
      · exact H c
  have hf : ∀ i,(centeredFamily B D A i).Nonempty := by
    rintro (i|(j|u))
    · exact card_pos.mp (by change 0<(F (e i).val).card; rw [hU]; omega)
    · exact card_pos.mp (by change 0<(F (t j)).card; rw [hU]; omega)
    · exact card_pos.mp (by change 0<(F c).card; rw [hU]; omega)
  have hdf (T : Finset α) (H : Hits (centeredFamily B D A) T) :
      Fintype.card (Fin (r-4) ⊕ (Fin 3 ⊕ Unit))≤T.card+2 := by
    have K := tau_le_of_hits_all ((hits_eq_inter_nonempty F T).1 ((hhit T).1 H))
    simp [Fintype.card_sum]
    unfold deficit at hdef
    omega
  have hleaf : ∃ i,(B i∩A).Nonempty := by
    let i : Fin (r-4) := ⟨0,by omega⟩
    let l := e i
    obtain ⟨walk⟩ := hconn l.val c
    have aux (a b : Fin r) (hne : a≠b)
        (ho : ∀ u,(intersectionGraph F).Adj a u → u=b)
        (w : (intersectionGraph F).Walk a b) : (intersectionGraph F).Adj a b := by
      cases w with
      | nil => exact (hne rfl).elim
      | @cons _ u _ adj _ => rwa [ho u adj] at adj
    have ha := aux l.val c (outside l).1 (only_center l) walk
    exact ⟨i,ha.2⟩
  have ht := triangle_has_no_common_color B D A hf hdf hleaf
  have H := finite_T_centered_weight s hs (r-4) (by omega) B D A hB hBD
    (fun i => hU (e i).val) (fun j => hU (t j)) (hU c) ht ha12.2 ha13.2 ha23.2
  rw [weight_from_hits_equiv _ _ s hhit] at H
  exact H

#print axioms finite_type_T_graph_weight
end XILONAI.FiniteT
