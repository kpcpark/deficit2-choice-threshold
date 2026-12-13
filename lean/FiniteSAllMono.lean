import FiniteSCombine
import FiniteSHorner7
namespace XILONAI.FiniteS
open Finset BipartiteChoice XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {κ α : Type*} [Fintype κ] [DecidableEq α]

private theorem horner_allowed_nodup : allowed.Nodup := by decide +kernel

private theorem horner_allowed_keys : ∀ k∈allowed,k∈hornerOrder := by decide +kernel

private theorem term_keys_replayed : ∀ t∈terms,t.Nodup ∧ ∀ k∈t,k∈hornerOrder := by
  intro t ht
  have hp := (List.mem_filter.mp ht).1
  have hs := pick_subset _ _ _ hp
  exact ⟨hs.nodup horner_allowed_nodup, fun k hk => horner_allowed_keys k (hs.subset hk)⟩

private theorem hornerCheck_eq_replayed (s : ℕ) : hornerCheck s = thresholdCheck s := by
  have H (z : Array ℕ) : (horner hornerOrder (weightedTerms s)).eval z =
      XILONAI.FiniteT.evalTerms s s z terms := by
    rw [horner_eq z _ _ (by
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact term_keys_replayed u hu)]
    rw [←fastEval_eq,fastEval,fold_add,zero_add]
    rfl
  simp only [hornerCheck,thresholdCheck,H]

theorem type_S_certified_with_isolated {r : ℕ} (F : Fin r → Finset α) (G : κ → Finset α)
    (s : ℕ) (hs : 6≤s) (hr1 : 1≤r) (hr5 : r≤5)
    (hD : Disjoint (palette F) (palette G))
    (hf : ∀ i,(F i).card=s) (hg : ∀ i,(G i).card=s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j))
    (hdef : ∀ T : Finset α, Hits F T → r≤T.card+2)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Sum.elim F G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  by_cases h7 : s=7
  · subst s
    exact type_S_from_finite_check F G 7 (by omega) ((hornerCheck_eq_replayed 7).symm.trans finiteS7_horner) hr1 hr5 hD hf hg hG hdef C hc hcover
  · exact type_S_six_or_at_least_eight F G s (by omega) hr1 hr5 hD hf hg hG hdef C hc hcover

#print axioms type_S_certified_with_isolated
end XILONAI.FiniteS
