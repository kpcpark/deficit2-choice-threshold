import FiniteTScan
namespace XILONAI.FiniteT
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checkT8 : checkT 8=true := by native_decide
#print axioms checkT8
end XILONAI.FiniteT
