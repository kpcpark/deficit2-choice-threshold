import ScanBase
namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check7 : checkTree 7 7 [] (alphabet 7)=true := by native_decide
#print axioms check7
end XILONAI.FiniteTypeC
