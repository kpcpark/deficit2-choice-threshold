import FiniteSHorner
namespace XILONAI.FiniteS
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem finiteS7_horner : hornerCheck 7 = true := by native_decide
theorem finiteS7_checked : thresholdCheck 7 = true := (hornerCheck_eq 7).symm.trans finiteS7_horner
#print axioms finiteS7_checked
end XILONAI.FiniteS
