import ScanBase
namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check8 : checkTree 8 8 [] (alphabet 8)=true := by native_decide
#print axioms check8
end XILONAI.FiniteTypeC
