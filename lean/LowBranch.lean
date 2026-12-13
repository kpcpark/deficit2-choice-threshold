import LowGain

namespace XilonLow
open Finset XilonDispersed XilonEnvelope XilonOverlap XilonGrid
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem low_disjoint_deficit (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hs : 18≤s) (hdu : d+∑ j ∈ I,u j = s) (hev : e+∑ j ∈ I,v j = s)
    (hH : energy I u v d e ≤ 3) :
    let x := 1/(s:ℝ)
    let f := (1-x)^s
    (normalizedCanonical s:ℝ) < disjointWeight I u v d e x+4*f^2*x^2 := by
  let x := 1/(s:ℝ)
  let f := (1-x)^s
  let X (i : ι) := (u i:ℝ)*x
  let Y (i : ι) := (v i:ℝ)*x
  let a := 1-(d:ℝ)*x
  let b := 1-(e:ℝ)*x
  have hsR : (18:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : (0:ℝ)<(s:ℝ) := by linarith
  have hx : 0<x := by unfold x; positivity
  have hx18 : x≤1/18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsR
  have hf : 0<f := pow_pos (by linarith only [hx18]) _
  have hf₁ : f≤1 := pow_le_one₀ (by linarith only [hx18]) (by linarith only [hx])
  have hsx : (s:ℝ)*x=1 := by unfold x; field_simp [hs₀.ne']
  obtain ⟨hde,hcap⟩ := energy_counts I u v d e hH
  have hd : (d:ℝ)*x≤4*x := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show d≤4 by omega)) hx.le
  have he : (e:ℝ)*x≤4*x := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show e≤4 by omega)) hx.le
  have hx₀ i : 0≤X i := by unfold X; positivity
  have hy₀ i : 0≤Y i := by unfold Y; positivity
  have hc i (hi : i∈I) : X i+Y i≤4*x := by
    unfold X Y
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap i hi) hx.le
  have ha₀ : 0≤a := by unfold a; linarith only [hd,hx18]
  have hb₀ : 0≤b := by unfold b; linarith only [he,hx18]
  have hfX : a*XilonLocal.P I X≤f := by
    have H := center_product I u d s hx.le (by linarith only [hx18])
      (by linarith only [hd,hx18])
      (fun i hi => by change X i≤1; linarith only [hc i hi,hy₀ i,hx18]) hdu
    have hpos : 0 ≤ pairs d+∑ i ∈ I,pairs (u i) :=
      add_nonneg (pairs_nonneg _) (sum_nonneg fun _ _=>pairs_nonneg _)
    have hh : Real.exp (-(pairs d+∑ i ∈ I,pairs (u i))*x^2)≤1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) (sq_nonneg _))
    exact H.trans (by simpa using mul_le_mul_of_nonneg_left hh hf.le)
  have hfY : b*XilonLocal.P I Y≤f := by
    have H := center_product I v e s hx.le (by linarith only [hx18])
      (by linarith only [he,hx18])
      (fun i hi => by change Y i≤1; linarith only [hc i hi,hx₀ i,hx18]) hev
    have hpos : 0 ≤ pairs e+∑ i ∈ I,pairs (v i) :=
      add_nonneg (pairs_nonneg _) (sum_nonneg fun _ _=>pairs_nonneg _)
    have hh : Real.exp (-(pairs e+∑ i ∈ I,pairs (v i))*x^2)≤1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos) (sq_nonneg _))
    exact H.trans (by simpa using mul_le_mul_of_nonneg_left hh hf.le)
  have hdot : (∑ i ∈ I,X i*Y i)≤x*(1+3*x) := by
    have H := dot_bound I u v d e s hdu hev
    have HH : (∑ i ∈ I,(u i:ℝ)*(v i:ℝ)) ≤ (s:ℝ)+3 := by unfold energy at hH; linarith only [H,hH]
    have heq : (∑ i ∈ I,X i*Y i) = (∑ i ∈ I,(u i:ℝ)*(v i:ℝ))*x^2 := by
      rw [sum_mul]
      exact sum_congr rfl fun i _=> by unfold X Y; ring
    rw [heq]
    have h := mul_le_mul_of_nonneg_right HH (sq_nonneg x)
    nlinarith only [h,congrArg (fun z : ℝ => z*x) hsx]
  have hl := model_loss I X Y ha₀ hb₀ hf.le (by positivity : 0≤x*(1+3*x))
    (by linarith only [hx18] : 4*x<1) (fun i _=>hx₀ i) (fun i _=>hy₀ i) hc hfX hfY hdot
  have hA : (1-f)^2 ≤ (1-a*XilonLocal.P I X)*(1-b*XilonLocal.P I Y) := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left hfX _) (sub_le_sub_left hfY _)
      (sub_nonneg.mpr hf₁) (sub_nonneg.mpr (hfX.trans hf₁))
  have HE := canonical_near s hs
  change _ ≤ (1-f)^2+f^2*x^2*J x at HE
  have H := K_lt_four hx.le hx18
  have H' := mul_lt_mul_of_pos_left H (show 0<f^2*x^2 from mul_pos (pow_pos hf _) (pow_pos hx _))
  change (normalizedCanonical s:ℝ)<XilonLocal.W I X Y a b+4*f^2*x^2
  unfold K at H'
  nlinarith only [hl,hA,HE,H']

theorem excludes_low_overlap (I : Finset ι) (u v g : ι → ℕ) (d e j s : ℕ)
    (hs : 18≤s) (hdu : d+∑ k ∈ I,u k = s) (hev : e+∑ k ∈ I,v k = s)
    (hH : energy I u v d e ≤ 3)
    (hgu : ∀ k ∈ I,g k≤u k) (hgv : ∀ k ∈ I,g k≤v k)
    (hpositive : 0<j ∨ ∃ k∈I,0<g k) :
    (normalizedCanonical s:ℝ) <
      weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ))
        (fun i => (g i:ℝ)/(s:ℝ)) (1-(d:ℝ)/(s:ℝ)) (1-(e:ℝ)/(s:ℝ)) ((j:ℝ)/(s:ℝ)) := by
  let x := 1/(s:ℝ)
  let f := (1-x)^s
  let X (i : ι) := (u i:ℝ)*x
  let Y (i : ι) := (v i:ℝ)*x
  let G (i : ι) := (g i:ℝ)*x
  let μ := (j:ℝ)*x
  let a := 1-(d:ℝ)*x
  let b := 1-(e:ℝ)*x
  have hsR : (18:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : (0:ℝ)<(s:ℝ) := by linarith
  have hx : 0<x := by unfold x; positivity
  have hx18 : x≤1/18 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsR
  have hxhalf : x<1/2 := hx18.trans_lt (by norm_num)
  have hsx : (s:ℝ)*x=1 := by unfold x; field_simp [hs₀.ne']
  have hf₀ : 0<f := pow_pos (by linarith only [hx18]) _
  have hfy : f≤Real.exp (-1) := (f_bounds s hx.le hxhalf hsx).2
  obtain ⟨hde,hcap⟩ := energy_counts I u v d e hH
  have hc i (hi : i∈I) : X i+Y i≤4*x := by
    unfold X Y
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap i hi) hx.le
  have hdeR : ((d:ℝ)+(e:ℝ))*x ≤4*x :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hde) hx.le
  have hD : 0≤(d:ℝ)*x := by positivity
  have hE : 0≤(e:ℝ)*x := by positivity
  have ha : 1-4*x≤a*b := by
    unfold a b
    nlinarith only [hdeR,mul_nonneg hD hE]
  have hab : 2-4*x≤a+b := by unfold a b; nlinarith only [hdeR]
  have ha₀ : 0≤a := by unfold a; nlinarith only [hdeR,hE,hx18]
  have hb₀ : 0≤b := by unfold b; nlinarith only [hdeR,hD,hx18]
  have ha₁ : a≤1 := sub_le_self _ hD
  have hb₁ : b≤1 := sub_le_self _ hE
  have hx₀ i (_ : i∈I) : 0≤X i := by unfold X; positivity
  have hy₀ i (_ : i∈I) : 0≤Y i := by unfold Y; positivity
  have hg₀ i (_ : i∈I) : 0≤G i := by unfold G; positivity
  have hm i (hi : i∈I) : X i+Y i≤1 := by linarith only [hc i hi,hx18]
  have hGx i (hi : i∈I) : G i≤X i :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hgu i hi) hx.le
  have hGy i (hi : i∈I) : G i≤Y i :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hgv i hi) hx.le
  have HA : (∑ i ∈ I,X i)=a := by
    have H : (d:ℝ)+∑ i ∈ I,(u i:ℝ) = (s:ℝ) := by exact_mod_cast hdu
    unfold X a
    rw [← sum_mul]
    nlinarith only [congrArg (fun z : ℝ => z*x) H,hsx]
  have HB : (∑ i ∈ I,Y i)=b := by
    have H : (e:ℝ)+∑ i ∈ I,(v i:ℝ) = (s:ℝ) := by exact_mod_cast hev
    unfold Y b
    rw [← sum_mul]
    nlinarith only [congrArg (fun z : ℝ => z*x) H,hsx]
  have hsum : (∑ i ∈ I,(X i+Y i))≤2 := by
    rw [sum_add_distrib,HA,HB]
    linarith only [ha₁,hb₁]
  have hpositive' : x≤μ ∨ ∃ i∈I,x≤G i := by
    rcases hpositive with hj | ⟨i,hi,hgi⟩
    · left
      unfold μ
      simpa using mul_le_mul_of_nonneg_right (show (1:ℝ)≤(j:ℝ) from by exact_mod_cast (show 1≤j by omega)) hx.le
    · right
      refine ⟨i,hi,?_⟩
      unfold G
      simpa using mul_le_mul_of_nonneg_right (show (1:ℝ)≤(g i:ℝ) from by exact_mod_cast (show 1≤g i by omega)) hx.le
  have hgain := strong_overlap_gain I X Y G hx hx18 hf₀.le hfy (by unfold μ; positivity)
    hx₀ hy₀ hc hg₀ hGx hGy ha hab hsum hpositive'
  have hzero := reduced_le_weight_zero I X Y a b ha₀ ha₁ hb₀ hb₁ hx₀ hy₀ hm
  have hdef := low_disjoint_deficit I u v d e s hs hdu hev hH
  change _ < XilonLocal.W I X Y a b+4*f^2*x^2 at hdef
  have hstrict : 4*f^2*x^2<(33:ℝ)/100*x*f^2 := by
    have h : 4*x<(33:ℝ)/100 := by linarith only [hx18]
    have HH := mul_lt_mul_of_pos_right h (mul_pos hx (pow_pos hf₀ 2))
    nlinarith only [HH]
  have hh : (normalizedCanonical s:ℝ) < weight I X Y G a b μ := by
    linarith only [hgain,hzero,hdef,hstrict]
  simpa only [X,Y,G,a,b,μ,x,mul_one_div] using hh

#print axioms low_disjoint_deficit
#print axioms excludes_low_overlap
end XilonLow
