import FreezeCriterion

namespace XILONAI.PositiveSource
open Finset
variable {ι : Type*} [DecidableEq ι]

noncomputable def bigBlocks (R : XilonGreedy.Run ι) (t : ℕ) : Finset ι := by
  classical
  exact (R.active t).filter fun i => (3:ℝ)/4 < R.mass i

theorem big_step (R : XilonGreedy.Run ι) (t : ℕ) (hcap : R.peak t≤1) :
    bigBlocks R (t+1) = (bigBlocks R t).erase (R.pick t) := by
  classical
  have hcap' : R.mass (R.pick t)≤1 := hcap
  have HL : ¬ (3:ℝ)/4 < R.mass (R.left t) := by
    rw [R.halfLeft]
    linarith only [hcap']
  have HR : ¬ (3:ℝ)/4 < R.mass (R.right t) := by
    rw [R.halfRight]
    linarith only [hcap']
  ext i
  simp only [bigBlocks,R.step,mem_filter,mem_erase,mem_insert]
  constructor
  · rintro ⟨hi,hm⟩
    rcases hi with rfl | rfl | hh
    · exact (HL hm).elim
    · exact (HR hm).elim
    · exact ⟨hh.1,hh.2,hm⟩
  · rintro ⟨hne,hi,hm⟩
    exact ⟨Or.inr (Or.inr ⟨hne,hi⟩),hm⟩

theorem peak_two (R : XilonGreedy.Run ι) (hcap : R.peak 0≤1)
    (htotal : (∑ i ∈ R.active 0,R.mass i)≤2) : R.peak 2≤3/4 := by
  classical
  let L := bigBlocks R 0
  have hcard : L.card≤2 := by
    have H : ((L.card:ℝ)*(3/4)) ≤ ∑ i ∈ L,R.mass i := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
    have Hsub : L ⊆ R.active 0 := filter_subset _ _
    have J := sum_le_sum_of_subset_of_nonneg Hsub (fun i _ _ => R.nonneg i)
    by_contra! h
    have HH : (3:ℝ)≤L.card := by exact_mod_cast (show 3≤L.card by omega)
    linarith only [H,J,htotal,HH]
  by_contra! h
  have hbefore (t : ℕ) (ht : t≤2) : (3:ℝ)/4 < R.peak t :=
    h.trans_le (R.peak_antitone ht)
  have hc t : R.peak t≤1 := (R.peak_antitone (Nat.zero_le t)).trans hcap
  have hp (t : ℕ) (ht : t≤2) : R.pick t ∈ bigBlocks R t :=
    mem_filter.mpr ⟨R.selected t,hbefore t ht⟩
  have H0 : (bigBlocks R 1).card + 1 = L.card := by
    change _ = (bigBlocks R 0).card
    rw [show (1:ℕ)=0+1 by rfl,big_step R 0 (hc 0),card_erase_of_mem (hp 0 (by decide))]
    have hn := card_pos.mpr (show L.Nonempty from ⟨_,hp 0 (by decide)⟩)
    change L.card - 1 + (0+1) = L.card
    omega
  have H1 : (bigBlocks R 2).card + 1 = (bigBlocks R 1).card := by
    rw [show (2:ℕ)=1+1 by rfl,big_step R 1 (hc 1),card_erase_of_mem (hp 1 (by decide))]
    have hn := card_pos.mpr (show (bigBlocks R 1).Nonempty from ⟨_,hp 1 (by decide)⟩)
    omega
  have ht := card_pos.mpr (show (bigBlocks R 2).Nonempty from ⟨_,hp 2 (by decide)⟩)
  omega

#print axioms peak_two
end XILONAI.PositiveSource
