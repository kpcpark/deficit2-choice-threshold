import FiniteSFast
namespace XILONAI.FiniteS
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem finiteS6_numeric_fast : fastCheck 6 = true := by native_decide
theorem finiteS6_numeric : thresholdCheck 6 = true := (fastCheck_eq 6).symm.trans finiteS6_numeric_fast
#print axioms finiteS6_numeric
end XILONAI.FiniteS
