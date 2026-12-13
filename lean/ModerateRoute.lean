import ModerateMass

namespace XILONAI.PositiveSource
open Finset XilonGrid XilonOverlap XilonDispersed
variable {ι : Type*} [DecidableEq ι]

theorem reduced_le_overlap (I : Finset ι) (x y g : ι → ℝ) (a b μ : ℝ)
    (hx : ∀ i ∈ I, 0≤x i) (hy : ∀ i ∈ I, 0≤y i)
    (hcap : ∀ i ∈ I, x i+y i≤1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hab : 1≤a+b) (hm : 0≤μ)
    (hg : ∀ i ∈ I, 0≤g i) (hgx : ∀ i ∈ I,g i≤x i) (hgy : ∀ i ∈ I,g i≤y i) :
    XilonLocal.W I x y a b ≤ weight I x y g a b μ := by
  have hc : a*b ≤ C a b μ := by
    unfold C
    nlinarith only [sq_nonneg μ,mul_nonneg hm (show 0≤a+b-1 by linarith)]
  have hc₁ : a*b≤1 := by
    simpa using (mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ)≤1))
  have hz : ∀ i ∈ I, 0≤rho x y g i := by
    intro i hi
    unfold rho
    linarith only [hcap i hi,hg i hi]
  have hP := P0_nonneg I x y g hz
  have hE := E_nonneg I x y g hz
    (fun i hi => mul_nonneg (sub_nonneg.mpr (hgx i hi)) (sub_nonneg.mpr (hgy i hi)))
  have hoverlap := internal_mono_zero I x y g 1 hx hy hcap hg hgx hgy
    (fun i hi => .inr (by linarith only [hcap i hi,hg i hi]))
  have hstep := mul_le_mul_of_nonneg_left hoverlap (mul_nonneg ha.1 hb.1)
  have hC := mul_le_mul_of_nonneg_right hc hP
  have hE' := mul_le_mul_of_nonneg_right hc₁ hE
  have eqP : P0 I x y (fun _ => 0) = XilonLocal.P0 I x y := by
    simp [P0,XilonLocal.P0,rho,XilonLocal.rho]
  have eqE : E I x y (fun _ => 0) = XilonLocal.E I x y := by
    simp [E,XilonLocal.E,P0,XilonLocal.P0,rho,XilonLocal.rho,pair]
  simp only [tail,one_mul,eqP,eqE] at hstep
  unfold XilonLocal.W weight tail
  linarith only [hC,hE',hstep]

theorem finite_band_group : ∀ i : Fin 5, groups (finiteBand i)=1 := by decide +kernel

theorem finite_band_start : ∀ i : Fin 5,
    lo (finiteBand i) = ((cap (18+i.val)+1:ℕ):ℚ)/(18+i.val:ℕ) := by decide +kernel

theorem moderate_natural_route (I : Finset ι) (u v g : ι → ℕ) (s : ℕ) (a b μ : ℝ)
    (hs : 18≤s) (ha₀ : (16:ℝ)/25 ≤ a) (ha₁ : a≤1) (hb₀ : (16:ℝ)/25 ≤ b) (hb₁ : b≤1)
    (ha : (∑ i ∈ I,(u i:ℝ)/(s:ℝ))=a) (hb : (∑ i ∈ I,(v i:ℝ)/(s:ℝ))=b)
    (hμ : 0≤μ) (hgu : ∀ i ∈ I,g i≤u i) (hgv : ∀ i ∈ I,g i≤v i)
    (hcap : ∀ i ∈ I, ((u i:ℝ)+(v i:ℝ))/(s:ℝ)≤3/4)
    (hex : ∃ i∈I, (s≤22 ∧ cap s<u i+v i) ∨
      (23≤s ∧ (517:ℝ)/1000 < ((u i:ℝ)+(v i:ℝ))/(s:ℝ))) :
    (normalizedCanonical s:ℝ) <
      weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ))
        (fun i => (g i:ℝ)/(s:ℝ)) a b μ := by
  obtain ⟨i,hi,hbnd⟩ := hex
  let x := fun i => (u i:ℝ)/(s:ℝ)
  let y := fun i => (v i:ℝ)/(s:ℝ)
  let z := fun i => (g i:ℝ)/(s:ℝ)
  have hs₀ : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have hx (i : ι) (_ : i∈I) : 0≤x i := by dsimp [x]; positivity
  have hy (i : ι) (_ : i∈I) : 0≤y i := by dsimp [y]; positivity
  have hc (i : ι) (hi : i∈I) : x i+y i≤3/4 := by simpa only [x,y,←add_div] using hcap i hi
  have hsum : 1≤a+b := by linarith only [ha₀,hb₀]
  apply lt_of_lt_of_le _ (reduced_le_overlap I x y z a b μ hx hy
    (fun i hi => (hc i hi).trans (by norm_num)) ⟨by linarith only [ha₀],ha₁⟩
    ⟨by linarith only [hb₀],hb₁⟩ hsum hμ (fun i hi => by dsimp [z]; positivity)
    (fun i hi => div_le_div_of_nonneg_right (by exact_mod_cast hgu i hi) hs₀.le)
    (fun i hi => div_le_div_of_nonneg_right (by exact_mod_cast hgv i hi) hs₀.le))
  rcases hbnd with ⟨h22,hlo⟩ | ⟨h23,hlo⟩
  · let k : Fin 5 := ⟨s-18,by omega⟩
    have hk : 18+k.val=s := by dsimp [k]; omega
    have ht := (finite_gap k).le
    rw [hk] at ht
    apply moderate_for_band I x y a b _ hx hy hc ha hb ha₀ ha₁ hb₀ hb₁
      (finiteBand k) (finite_band_group k) i hi _ ht
    rw [finite_band_start,hk]
    push_cast
    dsimp [x,y]
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show cap s+1≤u i+v i by omega)) hs₀.le
  · apply moderate_for_band I x y a b _ hx hy hc ha hb ha₀ ha₁ hb₀ hb₁
      .s23plus rfl i hi _ (XilonEnvelope.canonical_gap_strict s h23).le
    simpa [lo,x,y,←add_div] using hlo.le

#print axioms moderate_natural_route
end XILONAI.PositiveSource
