import CanonicalReviewerCheck
axiom xilon_intentionally_unauthorised : True
theorem contamination_probe : True := xilon_intentionally_unauthorised
run_cmd XILONAI.Reviewer.auditTheorem `contamination_probe
