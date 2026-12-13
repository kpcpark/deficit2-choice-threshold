import FiniteTScan
namespace XILONAI.FiniteT
open XILONAI.FiniteTypeC
set_option autoImplicit false

theorem finite_T_profile_lower (s ai bi ci d : ℕ) (z : Array ℕ) (L : List ℕ)
    (hs : 3≤s) (ha : ai<s) (hb : bi<s) (hc : ci<s)
    (hab : ai+1+(bi+1)≤s) (hac : ai+1+(ci+1)≤s) (hbc : bi+1+(ci+1)≤s)
    (hL : L.length=s-2) (hD : L.sum=d) (hd : d≤s)
    (hmem : (d,z)∈choices s (triangleCoeffs s (ai+1) (bi+1) (ci+1)) triangleMasks 0 (Array.replicate 16 0))
    (hcheck : checkT s=true) :
    let w := evalTerms s 3 (triangleCoeffs s (ai+1) (bi+1) (ci+1)) triCoverTerms
    let v := evalTerms s 4 z allCoverTerms
    limit s < (s:ℤ)^(s-1)*w+((v:ℤ)-(s:ℤ)*w)*avoidedProd s L := by
  intro w v
  have K1 := List.all_eq_true.mp hcheck ai (List.mem_range.mpr ha)
  have K2 := List.all_eq_true.mp K1 bi (List.mem_range.mpr hb)
  have K3 := List.all_eq_true.mp K2 ci (List.mem_range.mpr hc)
  simp only [not_lt_of_ge hab,not_lt_of_ge hac,not_lt_of_ge hbc,decide_false,Bool.false_or,if_false] at K3
  have K4 := List.all_eq_true.mp K3 (d,z) hmem
  simp only [decide_eq_true_eq] at K4
  let k : ℤ := (v:ℤ)-(s:ℤ)*w
  have key := avoidance_bounded s L (by omega) (by omega)
  rw [hL,hD] at key
  by_cases sign : k<0
  · have H : (avoidedProd s L:ℤ)≤maxProduct s (s-2) d := by exact_mod_cast key.2
    have I := mul_le_mul_of_nonpos_left H sign.le
    have Hj : ((Array.ofFn (n:=s+1) (fun d => maxProduct s (s-2) d.val))[d]?.getD 0) =
        maxProduct s (s-2) d := by
      have hh : d<s+1 := by omega
      simp [hh]
    have K : limit s < (s:ℤ)^(s-1)*w+k*maxProduct s (s-2) d := by
      simpa only [w,v,k,if_pos sign,Hj] using K4
    exact K.trans_le (add_le_add_right I _)
  · have J : ((s-d)*s^(s-2-1):ℕ)≤avoidedProd s L := key.1
    have H : (((s-d)*s^(s-2-1):ℕ):ℤ)≤avoidedProd s L := by exact_mod_cast J
    have I := mul_le_mul_of_nonneg_left H (le_of_not_gt sign)
    have K : limit s < (s:ℤ)^(s-1)*w+k*(((s-d)*s^(s-2-1):ℕ):ℤ) := by
      simpa only [w,v,k,if_neg sign] using K4
    exact K.trans_le (add_le_add_right I _)

#print axioms finite_T_profile_lower
end XILONAI.FiniteT
