import DispersedModel

namespace XilonDispersed
open Finset XilonLocal XilonGrid XilonEnvelope
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

noncomputable def energy (I : Finset ι) (u v : ι → ℕ) (d e : ℕ) :=
  pairs d+(∑ i ∈ I,pairs (u i))+pairs e+(∑ i ∈ I,pairs (v i))

noncomputable def disjointWeight (I : Finset ι) (u v : ι → ℕ) (d e : ℕ) (x : ℝ) :=
  W I (fun i => (u i:ℝ)*x) (fun i => (v i:ℝ)*x) (1-(d:ℝ)*x) (1-(e:ℝ)*x)

theorem disjoint_exclusion (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ) (h : ℝ)
    (hs : 3 ≤ s) (hh : h < 1)
    (hdu : d+∑ i ∈ I,u i = s) (hev : e+∑ i ∈ I,v i = s)
    (hd : (d:ℝ)/(s:ℝ) ≤ h) (he : (e:ℝ)/(s:ℝ) ≤ h)
    (hcap : ∀ i ∈ I, ((u i:ℝ)+(v i:ℝ))/(s:ℝ) ≤ h)
    (hfour : 4 ≤ energy I u v d e)
    (hcheck : endpoint (1/(s:ℝ)) h (energy I u v d e) < A) :
    (normalizedCanonical s : ℝ) < disjointWeight I u v d e (1/(s:ℝ)) := by
  let x : ℝ := 1/(s:ℝ)
  let f : ℝ := (1-x)^s
  let q : ℝ := 1-2*x
  let HA := pairs d+∑ i ∈ I,pairs (u i)
  let HB := pairs e+∑ i ∈ I,pairs (v i)
  let H := energy I u v d e
  have hEq : HA+HB = H := by unfold HA HB H energy; ring
  let X := fun i => (u i:ℝ)*x
  let Y := fun i => (v i:ℝ)*x
  let a := 1-(d:ℝ)*x
  let b := 1-(e:ℝ)*x
  have hsR : (3:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < (s:ℝ) := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hxhalf : x < 1/2 := by
    unfold x
    apply (div_lt_iff₀ hs₀).2
    linarith
  have hxs : (s:ℝ)*x = 1 := by unfold x; field_simp [hs₀.ne']
  have hf : 0 < f := pow_pos (by linarith) _
  have hx₀ i : 0 ≤ X i := by unfold X; positivity
  have hy₀ i : 0 ≤ Y i := by unfold Y; positivity
  have hc (i : ι) (hi : i ∈ I) : X i+Y i ≤ h := by simpa [X,Y,x,add_mul,div_eq_mul_inv] using hcap i hi
  have hd' : (d:ℝ)*x ≤ h := by simpa [x,div_eq_mul_inv] using hd
  have he' : (e:ℝ)*x ≤ h := by simpa [x,div_eq_mul_inv] using he
  have ha₀ : 0 ≤ a := by unfold a; linarith
  have hb₀ : 0 ≤ b := by unfold b; linarith
  have hHA : 0 ≤ HA := add_nonneg (pairs_nonneg _) (sum_nonneg fun _ _ => pairs_nonneg _)
  have hHB : 0 ≤ HB := add_nonneg (pairs_nonneg _) (sum_nonneg fun _ _ => pairs_nonneg _)
  have hHx : H*x^2 ≤ h := by
    have hu := center_energy I u d s x h hx.le hxs hd' (fun i hi => by
      change X i ≤ h
      linarith only [hc i hi,hy₀ i]) hdu
    have hv := center_energy I v e s x h hx.le hxs he' (fun i hi => by
      change Y i ≤ h
      linarith only [hc i hi,hx₀ i]) hev
    change HA*x^2 ≤ h/2 at hu
    change HB*x^2 ≤ h/2 at hv
    rw [← hEq,add_mul]
    linarith only [hu,hv]
  have hA : a*P I X ≤ f*Real.exp (-(HA*x^2)) := by
    have hh := center_product I u d s hx.le (by linarith) (by linarith)
      (fun i hi => by change X i ≤ 1; linarith only [hc i hi,hy₀ i,hh]) hdu
    simpa only [neg_mul] using hh
  have hB : b*P I Y ≤ f*Real.exp (-(HB*x^2)) := by
    have hh := center_product I v e s hx.le (by linarith) (by linarith)
      (fun i hi => by change Y i ≤ 1; linarith only [hc i hi,hx₀ i,hh]) hev
    simpa only [neg_mul] using hh
  have hF : (normalizedCanonical s : ℝ) ≤ (1-f)^2+f^2*x^2*J x := by
    by_cases hsub : 2*(s-1)^s ≤ s^s+(s-2)^s+s*(s-2)^(s-2)
    · have hId := normalized_identity s hs hsub
      change _ = 1-2*f+q^s*(1+x/q^2) at hId
      have hh := second_gap s hx.le hxhalf hxs
      change q^s*(1+x/q^2)-f^2 ≤ _ at hh
      rw [hId]
      nlinarith only [hh]
    · have hz : XILONAI.Energy.canonical s = 0 := by
        unfold XILONAI.Energy.canonical
        exact Nat.sub_eq_zero_of_le (le_of_not_ge hsub)
      simp [normalizedCanonical,hz]
      have hJ : 0 ≤ J x := by unfold J; positivity
      exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hJ)
  have hdot : (∑ i ∈ I, X i*Y i) ≤ x*(1+H*x) := by
    have heq : (∑ i ∈ I, X i*Y i) = (∑ i ∈ I, (u i:ℝ)*(v i:ℝ))*x^2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      unfold X Y
      ring
    rw [heq]
    have h := dot_bound I u v d e s hdu hev
    change (∑ i ∈ I, (u i:ℝ)*(v i:ℝ)) ≤ (s:ℝ)+HA+HB at h
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg x)
    nlinarith only [hh,hEq,congrArg (fun z : ℝ => z*x^2) hEq,
      congrArg (fun z : ℝ => z*x) hxs]
  have hP₁ : a*P I X ≤ f :=
    hA.trans (by
      have he := Real.exp_le_one_iff.2 (show -(HA*x^2) ≤ 0 from neg_nonpos.mpr
        (mul_nonneg hHA (sq_nonneg _)))
      simpa using mul_le_mul_of_nonneg_left he hf.le)
  have hP₂ : b*P I Y ≤ f :=
    hB.trans (by
      have he := Real.exp_le_one_iff.2 (show -(HB*x^2) ≤ 0 from neg_nonpos.mpr
        (mul_nonneg hHB (sq_nonneg _)))
      simpa using mul_le_mul_of_nonneg_left he hf.le)
  have hH₀ : 0 < H := by linarith only [hfour]
  have hW := model_loss I X Y ha₀ hb₀ hf.le (by positivity : 0 ≤ x*(1+H*x)) hh
    (fun i _ => hx₀ i) (fun i _ => hy₀ i) hc hP₁ hP₂ hdot
  have hW' : (1-a*P I X)*(1-b*P I Y)-f^2*x^2*B h*(1+H*x)^2 ≤ W I X Y a b := by
    convert hW using 1
    ring
  exact excludes_of_analytic_bounds hx hH₀ hh hHx hf (f_bounds s hx.le hxhalf hxs).2
    (mul_nonneg hHA (sq_nonneg _)) (mul_nonneg hHB (sq_nonneg _))
    (by linear_combination x^2*hEq) hA hB hF hW' hcheck

theorem energy_cap (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ) (x h : ℝ)
    (hx : 0 ≤ x) (hxs : (s:ℝ)*x = 1)
    (hd : (d:ℝ)*x ≤ h) (he : (e:ℝ)*x ≤ h)
    (hcap : ∀ i ∈ I, ((u i:ℝ)+(v i:ℝ))*x ≤ h)
    (hdu : d+∑ i ∈ I,u i = s) (hev : e+∑ i ∈ I,v i = s) :
    energy I u v d e*x^2 ≤ h := by
  have H := center_energy I u d s x h hx hxs hd (fun i hi => by
    have H := hcap i hi
    rw [add_mul] at H
    linarith only [H,show 0 ≤ (v i:ℝ)*x by positivity]) hdu
  have K := center_energy I v e s x h hx hxs he (fun i hi => by
    have H := hcap i hi
    rw [add_mul] at H
    linarith only [H,show 0 ≤ (u i:ℝ)*x by positivity]) hev
  unfold energy
  nlinarith only [H,K]

/-- All sizes ≥23 in the disjoint-centre dispersed branch with H≥4.
    The finite exceptional sizes 23–27 use the integral mass cap. -/
theorem excludes_dispersed_large (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hs : 23 ≤ s)
    (hdu : d+∑ i ∈ I,u i = s) (hev : e+∑ i ∈ I,v i = s)
    (hd : (d:ℝ)/(s:ℝ) ≤ 517/1000) (he : (e:ℝ)/(s:ℝ) ≤ 517/1000)
    (hcap : ∀ i ∈ I, ((u i:ℝ)+(v i:ℝ))/(s:ℝ) ≤ 517/1000)
    (hfour : 4 ≤ energy I u v d e) :
    (normalizedCanonical s : ℝ) < disjointWeight I u v d e (1/(s:ℝ)) := by
  let x : ℝ := 1/(s:ℝ)
  have hsR : (23:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < (s:ℝ) := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hxs : (s:ℝ)*x = 1 := by unfold x; field_simp [hs₀.ne']
  have ek (h : ℝ) (hh₁ : (d:ℝ)/(s:ℝ) ≤ h) (hh₂ : (e:ℝ)/(s:ℝ) ≤ h)
      (hm : ∀ i ∈ I, ((u i:ℝ)+(v i:ℝ))/(s:ℝ) ≤ h) :
      energy I u v d e ≤ h/x^2 := by
    apply (le_div_iff₀ (pow_pos hx _)).2
    exact energy_cap I u v d e s x h hx.le hxs
      (by simpa [x,div_eq_mul_inv] using hh₁)
      (by simpa [x,div_eq_mul_inv] using hh₂)
      (fun i hi => by simpa [x,div_eq_mul_inv] using hm i hi) hdu hev
  by_cases hn : 28 ≤ s
  · have hs' : (28:ℝ) ≤ (s:ℝ) := by exact_mod_cast hn
    have hx₂ : x ≤ 1/28 := by
      unfold x
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs'
    exact disjoint_exclusion I u v d e s (517/1000) (by omega) (by norm_num)
      hdu hev hd he hcap hfour (large_convex hx hx₂ hfour (ek _ hd he hcap))
  · let i : Fin 10 := ⟨s-18,by omega⟩
    have hsi : 18+i.val = s := by dsimp [i]; omega
    let h : ℝ := (cap s:ℝ)/(s:ℝ)
    have hcapdef : cap s = 517*s/1000 := by
      unfold cap
      split <;> try omega
      split <;> try omega
      split <;> omega
    have count (n : ℕ) (hn : (n:ℝ)/(s:ℝ) ≤ 517/1000) : (n:ℝ)/(s:ℝ) ≤ h := by
      have hh := (div_le_iff₀ hs₀).1 hn
      have hh' : (n:ℝ)*1000 ≤ 517*(s:ℝ) := by linarith only [hh]
      have hN : n*1000 ≤ 517*s := by exact_mod_cast hh'
      have hn' := (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).2 hN
      rw [← hcapdef] at hn'
      apply div_le_div_of_nonneg_right _ hs₀.le
      exact_mod_cast hn'
    have hD := count d hd
    have hE := count e he
    have hM k (hk : k ∈ I) : ((u k:ℝ)+(v k:ℝ))/(s:ℝ) ≤ h := by
      have hh := count (u k+v k) (by simpa using hcap k hk)
      simpa using hh
    have h₁ : h < 1 := by
      have HH : cap s < s := by
        rw [hcapdef]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000)).2 (by omega)
      exact (div_lt_one₀ hs₀).2 (by exact_mod_cast HH)
    have hU : (upper s:ℝ) = h/x^2 := by
      unfold upper
      rw [if_neg (by omega)]
      push_cast
      dsimp [h,x]
      field_simp [hs₀.ne']
    have hcheck := finite_convex i hfour (by rw [hsi,hU]; exact ek h hD hE hM)
    rw [hsi] at hcheck
    exact disjoint_exclusion I u v d e s h (by omega) h₁ hdu hev hD hE hM hfour hcheck

#print axioms disjoint_exclusion
#print axioms excludes_dispersed_large
end XilonDispersed
