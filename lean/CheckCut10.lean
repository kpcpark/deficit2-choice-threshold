import FastCut
namespace XILONAI.FiniteTypeC
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem checkCut10 : checkCut 10=true := by native_decide
#print axioms checkCut10
end XILONAI.FiniteTypeC
