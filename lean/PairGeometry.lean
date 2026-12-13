import PairSearch
import FiniteCover
namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals XILONAI.WeightedExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

def saturate (s : ℕ) (r : Row) : Row := ⟨r.u,r.v,r.u+r.v-s⟩

theorem saturate_valid (s : ℕ) (r : Row) (h : r.Valid s) : (saturate s r).Valid s := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  change r.u+r.v-s≤r.u ∧ r.u+r.v-s≤r.v ∧ r.u+r.v-(r.u+r.v-s)≤s
  exact ⟨by omega,by omega,by omega⟩

theorem U_saturate (s : ℕ) (l : List Row) : U (l.map (saturate s))=U l := by
  simp only [U,List.map_map]; rfl

theorem V_saturate (s : ℕ) (l : List Row) : V (l.map (saturate s))=V l := by
  simp only [V,List.map_map]; rfl

theorem geometry_pair_bound (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hs : 0<s) (bs : ∀ i, (B i).card=s)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (ha : A.card=s) (hd : D.card=s)
    (hs12 : 12≤s) (hs17 : s≤17)
    (hlt : combinatorialWeight s (Lists B A D) ≤ (XilonGrid.normalizedCanonical s:ℝ)) :
    let l := (geoRows B A D).map (saturate s)
    ((pairScore s (moment s l):ℤ):ℝ) ≤
      (s:ℝ)^(l.length+3)*combinatorialWeight s (Lists B A D) ∧ s≤U l+V l := by
  classical
  let I : Finset ι := univ
  let l := (geoRows B A D).map (saturate s)
  let x := fun i => (inc B A i:ℝ)/s
  let y := fun i => (inc B D i:ℝ)/s
  let g := fun i => (inc B (A∩D) i:ℝ)/s
  let z := XilonOverlap.sat x y
  let a := 1-(extMass B A:ℝ)/s
  let b := 1-(extMass B D:ℝ)/s
  let μ := ((extMass B (A∩D):ℕ):ℝ)/s
  let W := XilonOverlap.weight I x y g a b μ
  have heq : combinatorialWeight s (Lists B A D)=W := eq18_combinatorial B A D s hs bd bs
  have hz (i : ι) : z i=((saturate s (geoRow B A D i)).g:ℝ)/s := by
    have Hs : 0<(s:ℝ) := by positivity
    unfold z XilonOverlap.sat x y saturate geoRow
    dsimp only [Row.g]
    by_cases H : inc B A i+inc B D i≤s
    · have R : (inc B A i:ℝ)+(inc B D i:ℝ)≤s := by exact_mod_cast H
      have K : (inc B A i:ℝ)/s+(inc B D i:ℝ)/s-1≤0 := by
        rw [←add_div]
        exact sub_nonpos.mpr ((div_le_iff₀ Hs).2 (by simpa using R))
      simp [max_eq_right K,Nat.sub_eq_zero_of_le H]
    · have K : s ≤ inc B A i+inc B D i := by omega
      have R : (s:ℝ)≤(inc B A i:ℝ)+(inc B D i:ℝ) := by exact_mod_cast K
      have J : 0≤(inc B A i:ℝ)/s+(inc B D i:ℝ)/s-1 := by
        rw [←add_div]
        exact sub_nonneg.mpr ((le_div_iff₀ Hs).2 (by simpa using R))
      rw [max_eq_left J,Nat.cast_sub K,Nat.cast_add]
      field_simp
  have sl : l.length=I.card := by simp [l,I,geoRows]
  have hs₀ : (s:ℝ)≠0 := by positivity
  have balance (T : Finset α) (hT : T.card=s) :
      1-(extMass B T:ℝ)/s = (∑ i, (inc B T i:ℕ) : ℕ)/(s:ℝ) := by
    have H := center_balance B T bd
    rw [hT] at H
    have K : (extMass B T:ℝ)+((∑ i, inc B T i : ℕ):ℝ)=s := by exact_mod_cast H
    field_simp
    linarith
  have hA : XilonLocal.P I x = (PA s l:ℝ)/(s:ℝ)^I.card := by
    unfold XilonLocal.P
    have h (i : ι) : 1-x i = ((s-inc B A i:ℕ):ℝ)/s := by
      have hh := (card_le_card (inter_subset_left : B i ∩ A ⊆ B i)).trans_eq (bs i)
      dsimp [inc] at *
      rw [Nat.cast_sub hh]
      dsimp [x,inc]
      field_simp
    simp_rw [h]
    simpa only [PA,product,l,geoRows,geoRow,saturate,List.map_map,Function.comp_def,I] using
      real_prod I (fun i => s-inc B A i) s
  have hD : XilonLocal.P I y = (PD s l:ℝ)/(s:ℝ)^I.card := by
    unfold XilonLocal.P
    have h (i : ι) : 1-y i = ((s-inc B D i:ℕ):ℝ)/s := by
      have hh := (card_le_card (inter_subset_left : B i ∩ D ⊆ B i)).trans_eq (bs i)
      dsimp [inc] at *
      rw [Nat.cast_sub hh]
      dsimp [y,inc]
      field_simp
    simp_rw [h]
    simpa only [PD,product,l,geoRows,geoRow,saturate,List.map_map,Function.comp_def,I] using
      real_prod I (fun i => s-inc B D i) s
  have hN : XilonOverlap.P0 I x y z = (N s l:ℝ)/(s:ℝ)^I.card := by
    unfold XilonOverlap.P0
    have h (i : ι) : XilonOverlap.rho x y z i = ((saturate s (geoRow B A D i)).rho s:ℝ)/s := by
      obtain ⟨a,b,c⟩ := saturate_valid s _ (geo_valid B A D s bs i)
      unfold XilonOverlap.rho Row.rho
      rw [hz i]
      rw [Nat.cast_sub c,Nat.cast_sub (by omega),Nat.cast_add]
      dsimp [x,y,saturate,geoRow]
      field_simp
      ring
    simp_rw [h]
    simpa only [N,l,geoRows,List.map_map,Function.comp_def,I] using
      real_prod I (fun i => (saturate s (geoRow B A D i)).rho s) s
  have hE : XilonOverlap.E I x y z = (E s l:ℝ)/(s:ℝ)^(I.card+1) := by
    have hz' : z = fun i => ((saturate s (geoRow B A D i)).g:ℝ)/s := funext hz
    rw [hz']
    simpa only [l,I,geoRows,List.map_map,Function.comp_def, x, y, saturate, geoRow] using norm_E I (fun i => saturate s (geoRow B A D i)) s hs
      (fun i => saturate_valid s _ (geo_valid B A D s bs i))
  have aeq : a=(U l:ℝ)/s := by
    rw [show a=1-(extMass B A:ℝ)/s from rfl,balance A ha,←geo_U B A D]
    simp [l,U_saturate]
  have beq : b=(V l:ℝ)/s := by
    rw [show b=1-(extMass B D:ℝ)/s from rfl,balance D hd,←geo_V B A D]
    simp [l,V_saturate]
  have hU : U l≤s := by
    rw [show U l=U (geoRows B A D) by simp [l,U_saturate],geo_U]
    have H := center_balance B A bd
    omega
  have hV : V l≤s := by
    rw [show V l=V (geoRows B A D) by simp [l,V_saturate],geo_V]
    have H := center_balance B D bd
    omega
  have hS : 0<(s:ℝ) := by positivity
  have aok : 0≤a ∧ a≤1 := by
    rw [aeq]
    exact ⟨by positivity,(div_le_iff₀ hS).2 (by simpa using (show (U l:ℝ)≤s by exact_mod_cast hU))⟩
  have bok : 0≤b ∧ b≤1 := by
    rw [beq]
    exact ⟨by positivity,(div_le_iff₀ hS).2 (by simpa using (show (V l:ℝ)≤s by exact_mod_cast hV))⟩
  have hab : 1≤a+b := by
    apply XilonOverlap.mass_ge_one_of_gap
      ((XilonOverlap.small_band_canonical s hs12 hs17).trans (by norm_num))
      (XilonOverlap.small_band_gap s hs12 hs17) aok.1 aok.2 bok.1 bok.2 (heq ▸ hlt)
    · exact geometric_nonpositive B A D s hs bd bs ha hd
    · exact geometric_positive_general B A D s hs bd ha hd bs
  have hg (i : ι) : z i≤g i ∧ g i≤x i ∧ g i≤y i := by
    have v := geo_valid B A D s bs i
    have hg₀ : (saturate s (geoRow B A D i)).g≤(geoRow B A D i).g := by
      obtain ⟨h₁,h₂,h₃⟩ := v
      change (geoRow B A D i).u+(geoRow B A D i).v-s ≤ (geoRow B A D i).g
      omega
    rw [hz]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hg₀) hS.le,
      div_le_div_of_nonneg_right (by exact_mod_cast v.1) hS.le,
      div_le_div_of_nonneg_right (by exact_mod_cast v.2.1) hS.le⟩
  have HB := XilonOverlap.relaxed_overlap_bound I x y g a b μ aok bok hab
    (by dsimp [μ]; positivity) (fun i _ => hg i)
  change 1-a*XilonLocal.P I x-b*XilonLocal.P I y+a*b*XilonOverlap.tail I x y z 1≤W at HB
  unfold XilonOverlap.tail at HB
  rw [←heq,aeq,beq,hA,hD,hN,hE,←sl] at HB
  have Hscore :
      ((pairScore s (moment s l):ℤ):ℝ) =
      (s:ℝ)^(l.length+3)*(1-(U l:ℝ)/s*((PA s l:ℝ)/(s:ℝ)^l.length)-
      (V l:ℝ)/s*((PD s l:ℝ)/(s:ℝ)^l.length)+
      (U l:ℝ)/s*((V l:ℝ)/s)*(1*((N s l:ℝ)/(s:ℝ)^l.length)+
        (E s l:ℝ)/(s:ℝ)^(l.length+1))) := by
    unfold pairScore moment
    push_cast
    simp only [pow_add,pow_one]
    field_simp
    ring
  constructor
  · rw [Hscore]
    exact mul_le_mul_of_nonneg_left HB (by positivity)
  · rw [aeq,beq,←add_div] at hab
    have C := (le_div_iff₀ hS).1 hab
    simp only [one_mul] at C
    exact_mod_cast C

#print axioms geometry_pair_bound
end XILONAI.FiniteTypeC
