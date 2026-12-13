import PairSearch
import Restored14
namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pairs14 : checkPairs 14 relaxed14=true := by native_decide
#print axioms pairs14
end XILONAI.FiniteTypeC
