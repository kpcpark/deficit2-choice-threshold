import PairChunk16_0
import PairChunk16_1
import PairChunk16_2
import PairChunk16_3
import PairChunk16_4
import PairChunk16_5
import PairChunk16_6
import PairChunk16_7
import PairChunk16_8
import PairChunk16_9
import PairChunk16_10
import PairChunk16_11
import PairChunk16_12
import PairChunk16_13
import PairChunk16_14
import PairChunk16_15
import PairChunk16_16

namespace XILONAI.FiniteTypeC

theorem pairs16_from_chunks : checkPairs 16 relaxed16=true := by
  apply checkPairs_of_chunks
  intro k hk
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairChunk16_0
  · exact pairChunk16_1
  · exact pairChunk16_2
  · exact pairChunk16_3
  · exact pairChunk16_4
  · exact pairChunk16_5
  · exact pairChunk16_6
  · exact pairChunk16_7
  · exact pairChunk16_8
  · exact pairChunk16_9
  · exact pairChunk16_10
  · exact pairChunk16_11
  · exact pairChunk16_12
  · exact pairChunk16_13
  · exact pairChunk16_14
  · exact pairChunk16_15
  · exact pairChunk16_16
#print axioms pairs16_from_chunks
end XILONAI.FiniteTypeC
