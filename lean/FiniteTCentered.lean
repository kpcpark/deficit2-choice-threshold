import FiniteTTriangleCounts
import FiniteTGeometryNumeric
import LeeCaseInterfaces
namespace XILONAI.FiniteT
open Finset XILONAI.LeeBridge XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem finite_T_centered_weight (s : ℕ) (hs : s=6 ∨ s=7 ∨ s=8)
    (m : ℕ) (hm : m≤s-2) (B : Fin m → Finset α) (D : Fin 3 → Finset α) (A : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (bs : ∀ i,(B i).card=s) (ds : ∀ i,(D i).card=s) (asize : A.card=s)
    (ht : ∀ x : α, ¬ (x∈D 0 ∧ x∈D 1 ∧ x∈D 2))
    (h01 : (D 0∩D 1).Nonempty) (h02 : (D 0∩D 2).Nonempty) (h12 : (D 1∩D 2).Nonempty) :
    (XILONAI.Energy.canonical s:ℝ) < combinatorialWeight s (centeredFamily B D A) * (s:ℝ)^s := by
  let F := triangleFull D (A \ palette B)
  have hc : F 3 = A \ palette B := Fin.lastCases_last ..
  have htrim : trimCore F = D := by
    funext i
    change F i.castSucc = D i
    exact Fin.lastCases_castSucc i
  have E (i : Fin 3) : F i.castSucc = D i := Fin.lastCases_castSucc i
  have H0 : F 0=D 0 := E 0
  have H1 : F 1=D 1 := E 1
  have H2 : F 2=D 2 := E 2
  have tF : ∀ x : α, ¬ (x∈F 0 ∧ x∈F 1 ∧ x∈F 2) := by simpa only [H0,H1,H2] using ht
  have hf3 : (F 3).card≤s := by rw [hc]; exact (card_le_card sdiff_subset).trans_eq asize
  have sp : 0<s := by omega
  let losses (i : Fin m) := (B i∩A).card
  let L : List ℕ := List.ofFn losses ++ List.replicate (s-2-m) 0
  have Llen : L.length=s-2 := by simp [L]; omega
  have hsum : L.sum=s-(F 3).card := by
    rw [hc]
    simp only [L,List.sum_append,List.sum_ofFn,List.sum_replicate,nsmul_zero,add_zero]
    have H := center_mass_partition B A hB
    rw [asize] at H
    change (A \ palette B).card + ∑ i,losses i = s at H
    omega
  have M := finite_geometric_integer_margin F s L hs tF (by rw [H0,ds]) (by rw [H1,ds])
    (by rw [H2,ds]) hf3 (by rwa [H0,H1]) (by rwa [H0,H2]) (by rwa [H1,H2])
    Llen hsum
  dsimp only at M
  let v := combinatorialWeight s (coreWithCenter D (A \ palette B))
  let w := combinatorialWeight s D
  let p := ∏ i : Fin m, (1-((B i∩A).card:ℝ)/s)
  have W := three_core_scaled F s sp tF (by rw [H0,ds]) (by rw [H1,ds]) (by rw [H2,ds])
  dsimp only at W
  rw [htrim] at W
  have V := four_core_scaled F s sp tF
  rw [show combinatorialWeight s F = v from triangleFull_weight_eq s D _] at V
  have P : (avoidedProd s L:ℝ) = p*(s:ℝ)^(s-2) := by
    have P0 : ∏ i : Fin m, ((s - losses i:ℕ):ℝ) = p*(s:ℝ)^m := by
      unfold p
      have E : (∏ _i : Fin m, (s:ℝ)) = (s:ℝ)^m := by simp
      rw [←E,←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hi : losses i≤s := (card_le_card inter_subset_left).trans_eq (bs i)
      rw [Nat.cast_sub hi]
      have hsn : (s:ℝ)≠0 := by positivity
      change (s:ℝ)-losses i = (1-((losses i:ℕ):ℝ)/s)*s
      field_simp
    simp only [avoidedProd,L,List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn,
      List.map_replicate,List.prod_replicate,Nat.sub_zero,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,
      Function.comp_def]
    rw [P0,mul_assoc,←pow_add]
    congr 2
    omega
  have MR := (Int.cast_lt (R:=ℝ)).mpr M
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    XILONAI.FiniteTypeC.limit] at MR
  change (s:ℝ)^2*(XILONAI.Energy.canonical s:ℝ) <
    (s:ℝ)^(s-1)*_ + (_-(s:ℝ)*_)*(avoidedProd s L:ℝ) at MR
  simp only [coreArray] at V
  rw [←W,←V,P] at MR
  have p1 : (s:ℝ)^(s-1)*(s:ℝ)^3 = (s:ℝ)^(s+2) := by rw [←pow_add]; congr 1; omega
  have p2 : (s:ℝ)^4*(s:ℝ)^(s-2) = (s:ℝ)^(s+2) := by rw [←pow_add]; congr 1; omega
  have p3 : (s:ℝ)*(s:ℝ)^3 = (s:ℝ)^4 := by ring
  have R : (s:ℝ)^(s-1)*(w*(s:ℝ)^3) +
      (v*(s:ℝ)^4-(s:ℝ)*(w*(s:ℝ)^3))*(p*(s:ℝ)^(s-2)) =
        (w+(v-w)*p)*(s:ℝ)^(s+2) := by
    calc
      _ = w*((s:ℝ)^(s-1)*(s:ℝ)^3) +
          ((v*(s:ℝ)^4-w*((s:ℝ)*(s:ℝ)^3))*(p*(s:ℝ)^(s-2))) := by ring
      _ = _ := by
        rw [p1,p3,←sub_mul]
        have e : (v-w)*(s:ℝ)^4*(p*(s:ℝ)^(s-2)) =
            ((v-w)*p)*((s:ℝ)^4*(s:ℝ)^(s-2)) := by ring
        rw [e,p2]
        ring
  change (s:ℝ)^2*(XILONAI.Energy.canonical s:ℝ) <
    (s:ℝ)^(s-1)*(w*(s:ℝ)^3) + (v*(s:ℝ)^4-(s:ℝ)*(w*(s:ℝ)^3))*(p*(s:ℝ)^(s-2)) at MR
  rw [R,show w+(v-w)*p=combinatorialWeight s (centeredFamily B D A) from
    (weight_centered_formula B D A s sp hB hBD bs).symm,pow_add] at MR
  apply (mul_lt_mul_iff_right₀ (show 0<(s:ℝ)^2 by positivity)).mp
  nlinarith only [MR]


theorem finite_T_centered_cover_with_isolated {κ : Type*} [Fintype κ]
    (s : ℕ) (hs : s=6 ∨ s=7 ∨ s=8)
    (m : ℕ) (hm : m≤s-2) (B : Fin m → Finset α) (D : Fin 3 → Finset α) (A : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (bs : ∀ i,(B i).card=s) (ds : ∀ i,(D i).card=s) (asize : A.card=s)
    (ht : ∀ x : α, ¬ (x∈D 0 ∧ x∈D 1 ∧ x∈D 2))
    (h01 : (D 0∩D 1).Nonempty) (h02 : (D 0∩D 2).Nonempty) (h12 : (D 1∩D 2).Nonempty)
    (G : κ → Finset α) (hDG : Disjoint (palette (centeredFamily B D A)) (palette G))
    (hG : Pairwise fun i j => Disjoint (G i) (G j)) (gs : ∀ i,(G i).card=s)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Sum.elim (centeredFamily B D A) G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  have H := finite_T_centered_weight s hs m hm B D A hB hBD bs ds asize ht h01 h02 h12
  rw [←weight_isolated_extension (centeredFamily B D A) G hDG s (by omega) hG gs] at H
  apply H.trans_le
  apply weighted_completion _ s (by omega) _ C hc hcover
  rintro ((i|(j|u))|k)
  · exact (bs i).le
  · exact (ds j).le
  · exact asize.le
  · exact (gs k).le

#print axioms finite_T_centered_cover_with_isolated
#print axioms finite_T_centered_weight
end XILONAI.FiniteT
