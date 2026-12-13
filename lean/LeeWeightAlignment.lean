import CoreDomain
import BipartiteChoice.Statement
namespace XILONAI.LeeBridge
open Finset XILONAI.Transversals XILONAI.WeightedExtension
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem hits_eq_inter_nonempty {r : ℕ} (F : Fin r → Finset α) (T : Finset α) :
    Hits F T ↔ ∀ i,(T∩F i).Nonempty := by
  constructor
  · intro H i
    obtain ⟨x,hx,hy⟩ := H i
    exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  · intro H i
    obtain ⟨x,hx⟩ := H i
    exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩

theorem minHit_eq_lee {r : ℕ} (F : Fin r → Finset α) (T : Finset α) :
    MinHit F T ↔ BipartiteChoice.IsMinimalHittingSet F T := by
  have E : palette F = BipartiteChoice.colorSet F := rfl
  constructor
  · intro hin
    have H := (minHit_iff_no_proper _ _).mp hin
    refine ⟨⟨E ▸ minHit_palette F hin,(hits_eq_inter_nonempty _ _).1 H.1⟩,?_⟩
    intro U hU hhit
    exact H.2 U (mem_ssubsets.mp hU) ((hits_eq_inter_nonempty _ _).2 hhit.2)
  · rintro ⟨⟨hsub,hHit⟩,hM⟩
    refine (minHit_iff_no_proper _ _).mpr ⟨(hits_eq_inter_nonempty _ _).2 hHit,?_⟩
    intro U hU hhit
    exact hM U (mem_ssubsets.mpr hU) ⟨hU.subset.trans hsub,(hits_eq_inter_nonempty _ _).1 hhit⟩

theorem minimal_universe_eq_lee {r : ℕ} (F : Fin r → Finset α) :
    minimalUniverse F = BipartiteChoice.minimalHittingSets F := by
  classical
  ext T
  rw [mem_minimalUniverse,BipartiteChoice.minimalHittingSets,mem_filter,mem_powerset,minHit_eq_lee]
  exact ⟨fun h => ⟨h.1.1,h⟩,And.right⟩

theorem weight_eq_lee {r : ℕ} (F : Fin r → Finset α) (s : ℕ) :
    combinatorialWeight s F = BipartiteChoice.hittingWeight s F := by
  unfold combinatorialWeight BipartiteChoice.hittingWeight
  rw [minimal_universe_eq_lee]
  apply sum_congr rfl
  intro T _
  rw [absoluteWeight,one_div,inv_pow]

/-- Comparison with the finite canonical value, in Lee's weight vocabulary. -/
theorem type_T_of_lee_bound {r s : ℕ} (F : Fin r → Finset α)
    (hs : 9≤s) (sz : ∀ i,(F i).card≤s)
    (hLee : (11/16:ℝ)*BipartiteChoice.pConst≤BipartiteChoice.hittingWeight s F)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit F T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  change (11/16:ℝ)*(1-Real.exp (-1))≤BipartiteChoice.hittingWeight s F at hLee
  rw [←weight_eq_lee] at hLee
  exact XILONAI.TSBridge.cover_strict_from_weight s _ _ _ (by omega) hLee
    (XILONAI.TSBridge.strict_T_comparison s hs)
    (weighted_completion F s (by omega) sz C hc hcover)

#print axioms weight_eq_lee
#print axioms type_T_of_lee_bound
end XILONAI.LeeBridge
