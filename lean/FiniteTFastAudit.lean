import FiniteTScan
namespace XILONAI.FiniteT
open Finset
open BipartiteChoice

def fastCovers {r : ℕ} (S : Finset (Finset (Fin r))) (J : Finset (Fin r)) :
    Finset (Finset (Finset (Fin r))) :=
  S.powerset.filter (fun P => Covers P J ∧ ∀ Q ∈ P, ¬ Covers (P.erase Q) J)

theorem fastCovers_eq {r : ℕ} (S : Finset (Finset (Fin r))) (J : Finset (Fin r)) :
    fastCovers S J = minimalCovers S J := by
  ext P
  simp only [fastCovers, minimalCovers, mem_filter, mem_ssubsets]
  constructor
  · rintro ⟨hP,hc,hm⟩
    refine ⟨hP,hc,?_⟩
    intro R hr hR
    obtain ⟨Q,hQ,hQr⟩ := exists_of_ssubset hr
    apply hm Q hQ
    intro i hi
    obtain ⟨U,hU,hiU⟩ := mem_biUnion.mp (hR hi)
    exact mem_biUnion.mpr ⟨U,mem_erase.mpr
      ⟨fun h => hQr (h ▸ hU), hr.subset hU⟩,hiU⟩
  · rintro ⟨hP,hc,hm⟩
    exact ⟨hP,hc,fun Q hQ => hm _ (erase_ssubset hQ)⟩

set_option maxHeartbeats 0 in
theorem allCoverTerms_fast_exact :
    listCoverSets allCoverTerms = minimalCovers suppT univ := by
  rw [← fastCovers_eq]
  native_decide

set_option maxHeartbeats 0 in
theorem triCoverTerms_fast_exact : listCoverSets triCoverTerms =
    minimalCovers (suppT.filter (fun Q => (3:Fin 4)∉Q)) triSet := by
  rw [← fastCovers_eq]
  native_decide

#print axioms fastCovers_eq
#print axioms allCoverTerms_fast_exact
#print axioms triCoverTerms_fast_exact
end XILONAI.FiniteT
