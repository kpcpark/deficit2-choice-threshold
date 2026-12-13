import PairShards
import Restored16

namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pairChunk16_14 : checkPairChunk 16 relaxed16 14 = true := by native_decide
#print axioms pairChunk16_14
end XILONAI.FiniteTypeC
