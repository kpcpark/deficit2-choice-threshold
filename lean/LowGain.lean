import LowBounds
import OverlapModel

namespace XilonLow
open Finset XilonOverlap

variable {ι : Type*} [DecidableEq ι]

theorem strong_overlap_gain (I : Finset ι) (x y g : ι → ℝ) {a b μ δ f : ℝ}
    (hd : 0 < δ) (h18 : δ ≤ 1/18)
    (hf₀ : 0≤f) (hf₁ : f≤Real.exp (-1))
    (hμ : 0≤μ)
    (hX : ∀ i ∈ I, 0≤x i) (hY : ∀ i ∈ I, 0≤y i)
    (hcap : ∀ i ∈ I, x i+y i≤4*δ)
    (hg : ∀ i ∈ I, 0≤g i) (hgx : ∀ i ∈ I,g i≤x i) (hgy : ∀ i ∈ I,g i≤y i)
    (ha : 1-4*δ ≤ a*b) (hab : 2-4*δ ≤ a+b)
    (hs : ∑ i ∈ I,(x i+y i) ≤ 2)
    (hw : δ≤μ ∨ ∃ i∈I, δ≤g i) :
    weight I x y (fun _ => 0) a b 0 + (33:ℝ)/100*δ*f^2 ≤
      weight I x y g a b μ := by
  let c := a*b
  let q := (11:ℝ)/20*f^2
  have hcweak : 4*δ ≤ c := by
    change 1-4*δ≤c at ha
    linarith only [ha,h18]
  have hm i (hi : i∈I) : x i+y i≤1 := by linarith only [hcap i hi,h18]
  have hm' i (hi : i∈I) : g i=0 ∨ x i+y i≤c+g i := by
    right
    linarith only [hcweak,hcap i hi,hg i hi]
  have hP (J : Finset ι) (hJ : J⊆I) : q≤P0 J x y g := by
    have H := lower_P0 J (fun i => x i+y i) g hd.le h18 hf₀ hf₁
      (fun i hi => by
        have hI := hJ hi
        constructor
        · linarith only [hgx i hI,hY i hI]
        · linarith only [hcap i hI,hg i hI])
      (by
        calc
          _ ≤ ∑ i ∈ J,(x i+y i) := sum_le_sum (fun i hi => by linarith only [hg i (hJ hi)])
          _ ≤ ∑ i ∈ I,(x i+y i) :=
            sum_le_sum_of_subset_of_nonneg hJ (fun i hi _ => add_nonneg (hX i hi) (hY i hi))
          _ ≤ _ := hs)
    have he : (∏ i ∈ J, (1-(x i+y i-g i))) = P0 J x y g := by
      unfold P0
      apply prod_congr rfl
      intro i _
      unfold rho
      ring
    rwa [he] at H
  have hC : c ≤ C a b μ := by
    unfold c C
    have HH := mul_nonneg hμ (show 0≤a+b-1 by linarith only [hab,h18])
    linarith only [HH,sq_nonneg μ]
  have q₀ : 0≤q := by unfold q; positivity
  have hp₀ : 0≤P0 I x y g := q₀.trans (hP I (by rfl))
  have hCmono := mul_le_mul_of_nonneg_right hC hp₀
  rcases hw with hext | ⟨i,hi,hin⟩
  · have hh := weight_mono_zero I x y g (μ:=0) (by norm_num)
      (by linarith only [hab,h18]) hX hY hm hg hgx hgy hm'
    have hCstrong : (3:ℝ)/5*δ ≤ C a b μ-c := by
      unfold C c
      have hh := mul_le_mul_of_nonneg_right (show (3:ℝ)/5 ≤ a+b-1 by linarith only [hab,h18]) hμ
      linarith only [hh,hext,sq_nonneg μ]
    have hstep := mul_le_mul hCstrong (hP I (by rfl)) q₀
      (show 0≤C a b μ-c by linarith only [hC])
    unfold weight tail at hh ⊢
    have C0 : C a b 0=c := by simp [C,c]
    rw [C0] at hh ⊢
    dsimp [q] at hstep
    nlinarith only [hh,hstep]
  · let J := I.erase i
    have hJ : J⊆I := erase_subset _ _
    have hiJ : i∉J := notMem_erase _ _
    have hIJ : insert i J=I := insert_erase hi
    let zg : ι → ℝ := fun _ => 0
    have ht := internal_mono_zero J x y g c (fun j hj => hX j (hJ hj))
      (fun j hj => hY j (hJ hj)) (fun j hj => hm j (hJ hj))
      (fun j hj => hg j (hJ hj)) (fun j hj => hgx j (hJ hj))
      (fun j hj => hgy j (hJ hj)) (fun j hj => hm' j (hJ hj))
    have hPmono : P0 J x y zg ≤ P0 J x y g := by
      unfold P0
      apply prod_le_prod
      · intro j hj
        dsimp [rho,zg]
        linarith only [hm j (hJ hj)]
      · intro j hj
        dsimp [rho,zg]
        linarith only [hg j (hJ hj)]
    have hEn : 0 ≤ E J x y g :=
      E_nonneg J x y g (fun j hj => by unfold rho; linarith only [hm j (hJ hj),hg j (hJ hj)])
        (fun j hj => mul_nonneg (sub_nonneg.mpr (hgx j (hJ hj))) (sub_nonneg.mpr (hgy j (hJ hj))))
    have hstrong : (3:ℝ)/5 ≤ c-x i-y i+g i := by
      change 1-4*δ≤c at ha
      linarith only [ha,hcap i hi,hin,h18]
    have hbase := mul_le_mul hstrong (hP J hJ) q₀
      (show 0≤c-x i-y i+g i by linarith only [hstrong])
    have hgain : (3:ℝ)/5*δ*q ≤ g i*((c-x i-y i+g i)*P0 J x y g+E J x y g) := by
      have hStep := mul_le_mul hin (show (3:ℝ)/5*q ≤ (c-x i-y i+g i)*P0 J x y g+E J x y g by
        linarith only [hbase,hEn]) (mul_nonneg (by norm_num) q₀)
        (hg i hi)
      nlinarith only [hStep]
    have hh : tail I x y zg c + (3:ℝ)/5*δ*q ≤ tail I x y g c := by
      rw [← hIJ,tail_insert hiJ,tail_insert hiJ]
      have hρ : rho x y zg i=1-x i-y i := by simp [rho,zg]
      have hpair : pair x y zg i=x i*y i := by simp [pair,zg]
      rw [hρ,hpair]
      have hL := mul_le_mul_of_nonneg_left ht (show 0≤1-x i-y i by linarith only [hm i hi])
      have hR := mul_le_mul_of_nonneg_left hPmono (mul_nonneg (hX i hi) (hY i hi))
      unfold tail at hL ⊢
      unfold rho pair
      nlinarith only [hL,hR,hgain]
    unfold weight
    have C0 : C a b 0=c := by simp [C,c]
    rw [C0]
    change tail I x y (fun _ => 0) c + (3:ℝ)/5*δ*q ≤ tail I x y g c at hh
    unfold tail at hh ⊢
    dsimp [q] at hh
    linarith only [hh,hCmono]

#print axioms strong_overlap_gain
end XilonLow
