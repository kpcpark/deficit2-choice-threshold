import PairChunk17_0
import PairChunk17_1
import PairChunk17_2
import PairChunk17_3
import PairChunk17_4
import PairChunk17_5
import PairChunk17_6
import PairChunk17_7
import PairChunk17_8
import PairChunk17_9
import PairChunk17_10
import PairChunk17_11
import PairChunk17_12
import PairChunk17_13
import PairChunk17_14
import PairChunk17_15
import PairChunk17_16
import PairChunk17_17

namespace XILONAI.FiniteTypeC

theorem pairs17_from_chunks : checkPairs 17 relaxed17=true := by
  apply checkPairs_of_chunks
  intro k hk
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairChunk17_0
  · exact pairChunk17_1
  · exact pairChunk17_2
  · exact pairChunk17_3
  · exact pairChunk17_4
  · exact pairChunk17_5
  · exact pairChunk17_6
  · exact pairChunk17_7
  · exact pairChunk17_8
  · exact pairChunk17_9
  · exact pairChunk17_10
  · exact pairChunk17_11
  · exact pairChunk17_12
  · exact pairChunk17_13
  · exact pairChunk17_14
  · exact pairChunk17_15
  · exact pairChunk17_16
  · exact pairChunk17_17
#print axioms pairs17_from_chunks
end XILONAI.FiniteTypeC
