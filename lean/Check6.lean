import ScanBase
namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check6 : checkTree 6 6 [] (alphabet 6)=true := by native_decide
#print axioms check6
end XILONAI.FiniteTypeC
