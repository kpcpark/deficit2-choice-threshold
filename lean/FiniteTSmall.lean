import FiniteTNumeric
import FiniteT6
import FiniteT7
import FiniteT8
namespace XILONAI.FiniteT
open XILONAI.FiniteTypeC
set_option autoImplicit false

theorem finite_T_6_to_8_profiles (s ai bi ci d : ℕ) (z : Array ℕ) (L : List ℕ)
    (hs : s=6 ∨ s=7 ∨ s=8) (ha : ai<s) (hb : bi<s) (hc : ci<s)
    (hab : ai+1+(bi+1)≤s) (hac : ai+1+(ci+1)≤s) (hbc : bi+1+(ci+1)≤s)
    (hL : L.length=s-2) (hD : L.sum=d) (hd : d≤s)
    (hmem : (d,z)∈choices s (triangleCoeffs s (ai+1) (bi+1) (ci+1)) triangleMasks 0 (Array.replicate 16 0)) :
    let w := evalTerms s 3 (triangleCoeffs s (ai+1) (bi+1) (ci+1)) triCoverTerms
    let v := evalTerms s 4 z allCoverTerms
    limit s < (s:ℤ)^(s-1)*w+((v:ℤ)-(s:ℤ)*w)*avoidedProd s L := by
  apply finite_T_profile_lower s ai bi ci d z L (by omega) ha hb hc hab hac hbc hL hD hd hmem
  rcases hs with rfl|rfl|rfl
  · exact checkT6
  · exact checkT7
  · exact checkT8

#print axioms finite_T_6_to_8_profiles
end XILONAI.FiniteT
