import TriangleLower
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

theorem exists_minHit_subset (F : ι → Finset α) (T : Finset α) (ht : Hits F T) :
    ∃ R : Finset α,R⊆T ∧ MinHit F R := by
  classical
  by_cases H : MinHit F T
  · exact ⟨T,Subset.rfl,H⟩
  · have K : ∃ x∈T, Hits F (T.erase x) := by
      by_contra! h
      exact H ⟨ht,h⟩
    obtain ⟨x,hx,h⟩ := K
    obtain ⟨R,hR,hm⟩ := exists_minHit_subset F (T.erase x) h
    exact ⟨R,hR.trans (erase_subset _ _),hm⟩
termination_by T.card
decreasing_by exact card_erase_lt_of_mem hx

theorem weight_mono_from_hit (F : ι → Finset α) (G : κ → Finset α) (s : ℕ)
    (hs : 0<s) (hG : ∀ i,(G i).card≤s)
    (hHit : ∀ T, Hits G T → Hits F T) :
    combinatorialWeight s G≤combinatorialWeight s F := by
  classical
  let J := minimalUniverse G
  let I := minimalUniverse F
  have hn : ∀ T : Finset α, 0≤absoluteWeight s T := fun _ => by unfold absoluteWeight; positivity
  change (∑ T∈J,absoluteWeight s T)≤∑ R∈I,absoluteWeight s R
  calc
    _ ≤ ∑ T∈J,∑ R∈I, if R⊆T then absoluteWeight s T else 0 := by
      apply sum_le_sum
      intro T hT
      obtain ⟨R,hR,hh⟩ := exists_minHit_subset F T (hHit T ((mem_minimalUniverse G T).mp hT).1)
      have hi : R∈I := (mem_minimalUniverse _ _).mpr hh
      have K := single_le_sum (f:=fun a : Finset α => if a⊆T then absoluteWeight s T else 0)
        (fun a _ => by split <;> simp [hn]) hi
      simpa only [if_pos hR] using K
    _ = ∑ R∈I,∑ T∈J, if R⊆T then absoluteWeight s T else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro R _
      have H := extension_bound G s hs hG J R (fun T ht => (mem_minimalUniverse G T).mp ht)
      have E :
          (∑ T∈J, if R⊆T then absoluteWeight s T else 0) =
            absoluteWeight s R * extensionMass s J R := by
        unfold extensionMass
        rw [mul_sum]
        apply sum_congr rfl
        intro T _
        by_cases Hs : R⊆T
        · simp only [if_pos Hs,absoluteWeight,←pow_add]
          rw [Nat.add_comm R.card, Nat.sub_add_cancel (card_le_card Hs)]
        · simp [Hs]
      rw [E]
      exact (mul_le_mul_of_nonneg_left H (hn R)).trans_eq (mul_one _)

theorem weight_short_center_le (D : κ → Finset α) (A : Finset α) (s : ℕ)
    (hs : 0<s) (ds : ∀ i,(D i).card≤s) (ha : A.card≤s) :
    combinatorialWeight s (coreWithCenter D A) ≤ combinatorialWeight s D :=
  weight_mono_from_hit D (coreWithCenter D A) s hs
    (by rintro (i|u); exact ds i; exact ha)
    (fun _ h i => h (.inl i))

#print axioms weight_mono_from_hit
#print axioms weight_short_center_le
end XILONAI.WeightedExtension

namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

/-- At sufficiently large uniformity, the analytic core bound is the only
type-specific inequality still needed for a centered family. -/
theorem type_T_cover_of_reduced_bound (B : ι → Finset α) (D : κ → Finset α) (A : Finset α)
    (s : ℕ) (hs : 9≤s)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (bs : ∀ i,(B i).card=s) (asize : A.card=s) (ds : ∀ i,(D i).card≤s)
    (hcore : let w := combinatorialWeight s D
             let v := combinatorialWeight s (coreWithCenter D (A \ palette B))
             let z := 1-((A \ palette B).card:ℝ)/s
             (11/16)*(1-Real.exp (-1)) ≤ w+(v-w)*Real.exp (-z))
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (centeredFamily B D A) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) :=
  type_T_cover_from_core B D A s hs hB hBD bs asize ds
    (weight_short_center_le D _ s (by omega) ds
      ((card_le_card sdiff_subset).trans_eq asize)) hcore C hc hcover

#print axioms type_T_cover_of_reduced_bound
end XILONAI.WeightedExtension
