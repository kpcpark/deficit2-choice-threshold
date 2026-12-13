import FiniteTScan
namespace XILONAI.FiniteT
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checkT6 : checkT 6=true := by native_decide
#print axioms checkT6
end XILONAI.FiniteT
