import PermStats

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals XILONAI.WeightedExtension
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
set_option linter.unusedSectionVars false

def geoRow (B : ι → Finset α) (A D : Finset α) (i : ι) : Row :=
  ⟨inc B A i, inc B D i, inc B (A ∩ D) i⟩

noncomputable def geoRows (B : ι → Finset α) (A D : Finset α) :=
  (Finset.univ : Finset ι).toList.map (geoRow B A D)

theorem geo_valid (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (bs : ∀ i, (B i).card=s) (i : ι) : (geoRow B A D i).Valid s := by
  let L := B i ∩ A
  let R := B i ∩ D
  have he : B i ∩ (A∩D) = L∩R := by ext x; simp [L,R]; tauto
  have sub : L∪R ⊆ B i := union_subset inter_subset_left inter_subset_left
  have hu := (card_le_card sub).trans_eq (bs i)
  have hc := card_inter_add_card_union L R
  change (B i ∩ (A∩D)).card ≤ L.card ∧ (B i ∩ (A∩D)).card ≤ R.card ∧
    L.card+R.card-(B i ∩ (A∩D)).card≤s
  rw [he]
  exact ⟨card_le_card inter_subset_left,card_le_card inter_subset_right,by omega⟩

theorem geo_U (B : ι → Finset α) (A D : Finset α) :
    U (geoRows B A D)=∑ i, inc B A i := by
  simpa [U,geoRows,geoRow,List.map_map,Function.comp_def] using
    (sum_toList (Finset.univ : Finset ι) (inc B A)).symm

theorem geo_V (B : ι → Finset α) (A D : Finset α) :
    V (geoRows B A D)=∑ i, inc B D i := by
  simpa [V,geoRows,geoRow,List.map_map,Function.comp_def] using
    (sum_toList (Finset.univ : Finset ι) (inc B D)).symm

theorem geo_feasible (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hn : Fintype.card ι=s) (bs : ∀ i, (B i).card=s)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (ha : A.card=s) (hd : D.card=s) :
    (geoRows B A D).length=s ∧ (∀ r∈geoRows B A D,r.Valid s) ∧
      U (geoRows B A D)≤s ∧ V (geoRows B A D)≤s ∧
      extMass B (A∩D)≤s-max (U (geoRows B A D)) (V (geoRows B A D)) := by
  have LA := center_balance B A bd
  have LD := center_balance B D bd
  rw [ha,←geo_U B A D] at LA
  rw [hd,←geo_V B A D] at LD
  have jA : extMass B (A∩D) ≤ extMass B A := by
    unfold extMass
    rw [exterior_inter]
    exact card_le_card inter_subset_left
  have jD : extMass B (A∩D) ≤ extMass B D := by
    unfold extMass
    rw [exterior_inter]
    exact card_le_card inter_subset_right
  refine ⟨by simp [geoRows,hn], ?_, by omega, by omega, ?_⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact geo_valid B A D s bs i
  · omega

theorem real_prod (I : Finset ι) (f : ι → ℕ) (s : ℝ) :
    (∏ i ∈ I, (f i:ℝ)/s) = (((I.toList.map f).prod:ℕ):ℝ)/s^I.card := by
  rw [Finset.prod_div_distrib,Finset.prod_const,←Nat.cast_prod]
  congr 2
  rw [←Multiset.prod_coe]
  change _ = (Multiset.map f (↑I.toList)).prod
  rw [Finset.coe_toList]
  rfl

theorem norm_E (I : Finset ι) (f : ι → Row) (s : ℕ) (hs : 0<s)
    (hr : ∀ i, (f i).Valid s) :
    let x := fun i => ((f i).u:ℝ)/s
    let y := fun i => ((f i).v:ℝ)/s
    let g := fun i => ((f i).g:ℝ)/s
    XilonOverlap.E I x y g = (E s (I.toList.map f):ℝ)/(s:ℝ)^(I.card+1) := by
  intro x y g
  have hS : (s:ℝ)≠0 := by positivity
  have hR (i : ι) : XilonOverlap.rho x y g i = ((f i).rho s:ℝ)/s := by
    obtain ⟨a,b,c⟩ := hr i
    unfold XilonOverlap.rho Row.rho x y g
    rw [Nat.cast_sub c,Nat.cast_sub (by omega),Nat.cast_add]
    field_simp
    ring
  have hP (i : ι) : XilonOverlap.pair x y g i = ((f i).pair:ℝ)/(s:ℝ)^2 := by
    obtain ⟨a,b,_⟩ := hr i
    unfold XilonOverlap.pair x y g Row.pair
    rw [Nat.cast_mul,Nat.cast_sub a,Nat.cast_sub b]
    field_simp
  induction I using Finset.induction_on with
  | empty => simp [XilonOverlap.E,E]
  | @insert i I hi ih =>
    have HN : XilonOverlap.P0 I x y g = (N s (I.toList.map f):ℝ)/(s:ℝ)^I.card := by
      unfold XilonOverlap.P0
      simp_rw [hR]
      simpa only [N,List.map_map,Function.comp_def] using real_prod I (fun i => (f i).rho s) s
    rw [XilonOverlap.E_insert hi,ih,HN,E_perm s ((toList_insert_perm I i hi).map f),
      List.map_cons,E,Finset.card_insert_of_notMem hi,hR,hP]
    push_cast
    simp only [pow_add,pow_one]
    field_simp

omit [DecidableEq ι] in
theorem geometry_weight (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hs : 0<s) (bs : ∀ i, (B i).card=s)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (ha : A.card=s) (hd : D.card=s) :
    combinatorialWeight s (Lists B A D) =
      weightsOfMoments s (extMass B (A∩D)) (geoRows B A D) := by
  classical
  let I : Finset ι := univ
  let l := geoRows B A D
  let x := fun i => (inc B A i:ℝ)/s
  let y := fun i => (inc B D i:ℝ)/s
  let g := fun i => (inc B (A∩D) i:ℝ)/s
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
    simpa only [PA,product,l,geoRows,geoRow,List.map_map,Function.comp_def,I] using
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
    simpa only [PD,product,l,geoRows,geoRow,List.map_map,Function.comp_def,I] using
      real_prod I (fun i => s-inc B D i) s
  have hN : XilonOverlap.P0 I x y g = (N s l:ℝ)/(s:ℝ)^I.card := by
    unfold XilonOverlap.P0
    have h (i : ι) : XilonOverlap.rho x y g i = ((geoRow B A D i).rho s:ℝ)/s := by
      obtain ⟨a,b,c⟩ := geo_valid B A D s bs i
      unfold XilonOverlap.rho Row.rho
      rw [Nat.cast_sub c,Nat.cast_sub (by omega),Nat.cast_add]
      dsimp [x,y,g,geoRow]
      field_simp
      ring
    simp_rw [h]
    simpa only [N,l,geoRows,List.map_map,Function.comp_def,I] using
      real_prod I (fun i => (geoRow B A D i).rho s) s
  have hE : XilonOverlap.E I x y g = (E s l:ℝ)/(s:ℝ)^(I.card+1) :=
    norm_E I (geoRow B A D) s hs (geo_valid B A D s bs)
  rw [eq18_combinatorial B A D s hs bd bs]
  change XilonOverlap.weight I x y g _ _ _ = weightsOfMoments s _ l
  unfold XilonOverlap.weight XilonOverlap.tail weightsOfMoments
  rw [balance A ha,balance D hd,←geo_U B A D,←geo_V B A D,hA,hD,hN,hE,sl]
  ring

#print axioms geo_feasible
#print axioms geometry_weight
end XILONAI.FiniteTypeC
