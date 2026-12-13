import PairShards
import Restored17

namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pairChunk17_16 : checkPairChunk 17 relaxed17 16 = true := by native_decide
#print axioms pairChunk17_16
end XILONAI.FiniteTypeC
