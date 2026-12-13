import CheckSuffix13
import SuffixBridge
import FastBridge
import CutBridge
import CheckCut9
import CheckCut10
import CheckCut11
import CheckCut12

import PairCover
import Pairs14
import Pairs15
import Pairs16
import Pairs17FromChunks

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Finite certificates combined with the verified analytic range. -/
theorem type_C_pair_range (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 6≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  by_cases large : 18≤m+2
  · exact type_C_cover_above18 B A D m large hn bd bs ha hd cover hcard hcover
  by_cases small : m+2≤8
  · exact type_C_cover_six_to_eight B A D m (by omega) hn bd bs ha hd cover hcard hcover
  by_cases H9 : m+2=9
  · exact type_C_cut_cover B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H9] using checkCut9)
  by_cases H10 : m+2=10
  · exact type_C_cut_cover B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H10] using checkCut10)
  by_cases H11 : m+2=11
  · exact type_C_cut_cover B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H11] using checkCut11)
  by_cases H12 : m+2=12
  · exact type_C_cut_cover B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H12] using checkCut12)
  by_cases H13 : m+2=13
  · exact type_C_suffix_cover B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H13] using checkSuffix13)
  by_cases H14 : m+2=14
  · exact type_C_pair_cover B A D m (by omega) (by omega) hn bd bs ha hd cover hcard hcover relaxed14
      (by simpa only [H14] using pairs14) (by simpa only [H14] using restore14)
  by_cases H15 : m+2=15
  · exact type_C_pair_cover B A D m (by omega) (by omega) hn bd bs ha hd cover hcard hcover relaxed15
      (by simpa only [H15] using pairs15) (by simpa only [H15] using restore15)
  by_cases H16 : m+2=16
  · exact type_C_pair_cover B A D m (by omega) (by omega) hn bd bs ha hd cover hcard hcover relaxed16
      (by simpa only [H16] using pairs16) (by simpa only [H16] using restore16)
  by_cases H17 : m+2=17
  · exact type_C_pair_cover B A D m (by omega) (by omega) hn bd bs ha hd cover hcard hcover relaxed17
      (by simpa only [H17] using pairs17_from_chunks) (by simpa only [H17] using restore17)
  omega

#print axioms type_C_pair_range
end XILONAI.FiniteTypeC
