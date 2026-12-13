import OverlapModel
import DisjointBranch
import LargePhase

namespace XilonOverlap
open Finset XilonGrid XilonDispersed

variable {ι : Type*} [DecidableEq ι]

theorem overlap_large_of_ab (I : Finset ι) (u v : ι → ℕ) (g : ι → ℝ) (μ : ℝ)
    (d e s : ℕ) (hs : 23 ≤ s)
    (hdu : d+∑ i ∈ I,u i = s) (hev : e+∑ i ∈ I,v i = s)
    (hcap : ∀ i ∈ I, ((u i:ℝ)+(v i:ℝ))/(s:ℝ) ≤ 517/1000)
    (hfour : 4 ≤ energy I u v d e)
    (hμ : 0 ≤ μ)
    (hg : ∀ i ∈ I, 0 ≤ g i) (hgu : ∀ i ∈ I, g i ≤ (u i:ℝ)/(s:ℝ))
    (hgv : ∀ i ∈ I, g i ≤ (v i:ℝ)/(s:ℝ))
    (ha : (16:ℝ)/25 ≤ 1-(d:ℝ)/(s:ℝ)) (hb : (16:ℝ)/25 ≤ 1-(e:ℝ)/(s:ℝ))
    (hab : (517:ℝ)/1000 ≤ (1-(d:ℝ)/(s:ℝ))*(1-(e:ℝ)/(s:ℝ))) :
    (normalizedCanonical s : ℝ) <
      weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ)) g
          (1-(d:ℝ)/(s:ℝ)) (1-(e:ℝ)/(s:ℝ)) μ := by
  let x (i : ι) := (u i:ℝ)/(s:ℝ)
  let y (i : ι) := (v i:ℝ)/(s:ℝ)
  let a := 1-(d:ℝ)/(s:ℝ)
  let b := 1-(e:ℝ)/(s:ℝ)
  have hs₀ : (0:ℝ) < (s:ℝ) := by
    exact_mod_cast (show 0 < s by omega)
  have hda : 0 ≤ (d:ℝ)/(s:ℝ) := by positivity
  have heb : 0 ≤ (e:ℝ)/(s:ℝ) := by positivity
  have ha₁ : a ≤ 1 := by unfold a; linarith
  have hb₁ : b ≤ 1 := by unfold b; linarith
  have ha₀ : 0 ≤ a := by
    change (16:ℝ)/25 ≤ a at ha
    linarith only [ha]
  have hb₀ : 0 ≤ b := by
    change (16:ℝ)/25 ≤ b at hb
    linarith only [hb]
  have hasum : 1 ≤ a+b := by change (16:ℝ)/25 ≤ a at ha; change (16:ℝ)/25 ≤ b at hb; linarith
  have hd : (d:ℝ)/(s:ℝ) ≤ 517/1000 := by linarith only [ha]
  have he : (e:ℝ)/(s:ℝ) ≤ 517/1000 := by linarith only [hb]
  have hx i (_ : i ∈ I) : 0 ≤ x i := by unfold x; positivity
  have hy i (_ : i ∈ I) : 0 ≤ y i := by unfold y; positivity
  have hcap' i (hi : i ∈ I) : x i+y i ≤ (517:ℝ)/1000 := by
    unfold x y
    rw [← add_div]
    exact hcap i hi
  have hm i (hi : i ∈ I) : x i+y i ≤ 1 := (hcap' i hi).trans (by norm_num)
  have hc i (hi : i ∈ I) : g i=0 ∨ x i+y i ≤ a*b+g i := by
    right
    have H : (517:ℝ)/1000 ≤ a*b := hab
    linarith only [H,hcap' i hi,hg i hi]
  have hzero := reduced_le_weight_zero I x y a b ha₀ ha₁ hb₀ hb₁ hx hy hm
  have hbase := excludes_dispersed_large I u v d e s hs hdu hev hd he hcap hfour
  have hdis : disjointWeight I u v d e (1/(s:ℝ)) = XilonLocal.W I x y a b := by
    unfold disjointWeight x y a b
    simp only [mul_one_div]
  rw [hdis] at hbase
  exact hbase.trans_le (hzero.trans (weight_mono_zero I x y g hμ hasum hx hy hm hg hgu hgv hc))

/-- The same exclusion when the exterior lower bound is supplied in its
    original deficit form, using the uniform analytic bound from the prior stage. -/
theorem excludes_overlap_large (I : Finset ι) (u v : ι → ℕ) (g : ι → ℝ) (μ : ℝ)
    (d e s : ℕ) (hs : 23 ≤ s)
    (hdu : d+∑ i ∈ I,u i = s) (hev : e+∑ i ∈ I,v i = s)
    (hcap : ∀ i ∈ I, ((u i:ℝ)+(v i:ℝ))/(s:ℝ) ≤ 517/1000)
    (hfour : 4 ≤ energy I u v d e)
    (hμ : 0 ≤ μ)
    (hg : ∀ i ∈ I, 0 ≤ g i) (hgu : ∀ i ∈ I, g i ≤ (u i:ℝ)/(s:ℝ))
    (hgv : ∀ i ∈ I, g i ≤ (v i:ℝ)/(s:ℝ))
    (hdeficit :
      (Real.exp (-1)*(1-Real.exp (-1))/2)*(((d:ℝ)/(s:ℝ))^2+((e:ℝ)/(s:ℝ))^2) ≤
      weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ)) g
        (1-(d:ℝ)/(s:ℝ)) (1-(e:ℝ)/(s:ℝ)) μ-(1-Real.exp (-1))^2) :
    (normalizedCanonical s : ℝ) <
      weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ)) g
          (1-(d:ℝ)/(s:ℝ)) (1-(e:ℝ)/(s:ℝ)) μ := by
  by_contra! h
  have hs₀ : (0:ℝ) < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hda : 0 ≤ (d:ℝ)/(s:ℝ) := by positivity
  have heb : 0 ≤ (e:ℝ)/(s:ℝ) := by positivity
  let a := 1-(d:ℝ)/(s:ℝ)
  let b := 1-(e:ℝ)/(s:ℝ)
  have hde : 1-a = (d:ℝ)/(s:ℝ) := by unfold a; ring
  have hee : 1-b = (e:ℝ)/(s:ℝ) := by unfold b; ring
  have hD (c : ℝ) (hc : 0 ≤ c) : 1-c ≤ 1 := by linarith
  have hd := hD ((d:ℝ)/(s:ℝ)) hda
  have he := hD ((e:ℝ)/(s:ℝ)) heb
  have H := XilonEnvelope.center_thresholds s hs a b _ hd he h
    (by rw [hde,hee]; exact hdeficit)
  exact (not_lt_of_ge h) (overlap_large_of_ab I u v g μ d e s hs hdu hev hcap hfour hμ hg hgu hgv H.1 H.2.1 H.2.2.le)

#print axioms overlap_large_of_ab
#print axioms excludes_overlap_large
end XilonOverlap
