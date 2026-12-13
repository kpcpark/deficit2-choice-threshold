import PairShards
import Restored17

namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pairChunk17_13 : checkPairChunk 17 relaxed17 13 = true := by native_decide
#print axioms pairChunk17_13
end XILONAI.FiniteTypeC
