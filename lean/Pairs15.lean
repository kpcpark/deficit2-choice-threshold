import PairSearch
import Restored15
namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pairs15 : checkPairs 15 relaxed15=true := by native_decide
#print axioms pairs15
end XILONAI.FiniteTypeC
