import FiniteTGeometryRows
import FiniteTSmall
namespace XILONAI.FiniteT
open Finset XILONAI.FiniteTypeC
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem finite_geometric_integer_margin (F : Fin 4 → Finset α) (s : ℕ) (L : List ℕ)
    (hs : s=6 ∨ s=7 ∨ s=8)
    (htri : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2))
    (h0 : (F 0).card=s) (h1 : (F 1).card=s) (h2 : (F 2).card=s) (h3 : (F 3).card≤s)
    (h01 : (F 0∩F 1).Nonempty) (h02 : (F 0∩F 2).Nonempty) (h12 : (F 1∩F 2).Nonempty)
    (hL : L.length=s-2) (hD : L.sum=s-(F 3).card) :
    let u := atoms F
    let x := triangleCoeffs s (u 3+u 11) (u 5+u 13) (u 6+u 14)
    let z := #[0,u 1,u 2,u 3,u 4,u 5,u 6,0,u 8,u 9,u 10,u 11,u 12,u 13,u 14,0]
    let w := evalTerms s 3 x triCoverTerms
    let v := evalTerms s 4 z allCoverTerms
    limit s < (s:ℤ)^(s-1)*w+((v:ℤ)-(s:ℤ)*w)*avoidedProd s L := by
  obtain ⟨pa,pb,pc,hab,hac,hbc,hm⟩ :=
    finite_geometric_candidate F s htri h0 h1 h2 h3 h01 h02 h12
  let a := atoms F 3+atoms F 11
  let b := atoms F 5+atoms F 13
  let c := atoms F 6+atoms F 14
  have ea : a-1+1=a := by dsimp [a] at *; omega
  have eb : b-1+1=b := by dsimp [b] at *; omega
  have ec : c-1+1=c := by dsimp [c] at *; omega
  have H := finite_T_6_to_8_profiles s (a-1) (b-1) (c-1) (s-(F 3).card) _ L hs
    (by change a+b≤s at hab; omega) (by change a+b≤s at hab; omega)
    (by change a+c≤s at hac; omega)
    (by simpa only [ea,eb] using hab) (by simpa only [ea,ec] using hac)
    (by simpa only [eb,ec] using hbc) hL hD (Nat.sub_le ..)
    (by simpa only [ea,eb,ec] using hm)
  simpa only [ea,eb,ec,a,b,c] using H

#print axioms finite_geometric_integer_margin
end XILONAI.FiniteT
