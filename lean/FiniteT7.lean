import FiniteTScan
namespace XILONAI.FiniteT
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checkT7 : checkT 7=true := by native_decide
#print axioms checkT7
end XILONAI.FiniteT
