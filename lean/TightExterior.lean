import ForcedMarginal
namespace XILONAI.FiniteTypeC
set_option autoImplicit false

/-- Strengthen the exterior term by a known amount of additional mass.
The neutral-product floor still uses the original prefix. -/
def tightLower (s : ℕ) (p : List Row) (r k : ℕ) : ℤ :=
  let f := floorF s (U p+r*k) (V p)
  let L := neutralMin s r (U p) (V p)
  (s:ℤ)^(p.length+r+2) -
    (s:ℤ)*((PA s p:ℤ)*minBalanced s r (U p) k + (PD s p:ℤ)*balanced s r (V p)) +
    (s:ℤ)*(E s p:ℤ)*L +
    (N s p:ℤ)*f*(if 0≤f then (L:ℤ) else (s:ℤ)^r)

theorem tightLower_sound (s j k : ℕ) (p l : List Row) (hr : 0<l.length)
    (hk : ∀ x∈l,k≤x.u) (h₆ : 6≤s) (h₁₇ : s≤17) (hrs : l.length≤s)
    (hu : U (p++l)≤s) (hv : V (p++l)≤s) (hj : j≤s-max (U (p++l)) (V (p++l))) :
    tightLower s p l.length k ≤ scaledScore s j (p++l) := by
  let L := neutralMin s l.length (U p) (V p)
  let f := floorF s (U p+l.length*k) (V p)
  have hforced : l.length*k≤U l := by
    rw [Nat.mul_comm]; exact sum_U_lower l k hk
  have hU : U p+U l≤s := by simpa only [U_app] using hu
  have hV : V p+V l≤s := by simpa only [V_app] using hv
  have MU : (U p+U l)*PA s l ≤ minBalanced s l.length (U p) k := by
    simpa [U,PA,product,List.map_map,Function.comp_def] using
      minBalanced_sound s (U p) k (l.map Row.u) h₆ h₁₇ (by simpa)
        (by simpa [U] using hU) (by intro x hx; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx; exact hk z hz)
  have MV : (V p+V l)*PD s l ≤ marginal s l.length (V p) := by
    simpa [V,PD,product,List.map_map,Function.comp_def] using
      marginal_sound s (V p) (l.map Row.v) hV
  have LUA : ((U p:ℤ)+U l)*(PA s l:ℤ)≤minBalanced s l.length (U p) k := by exact_mod_cast MU
  have LVD : ((V p:ℤ)+V l)*(PD s l:ℤ)≤balanced s l.length (V p) := by
    exact_mod_cast MV.trans (balanced_sound s l.length (V p) h₆ h₁₇ hrs (by omega))
  have XA := mul_le_mul_of_nonneg_left LUA (by positivity : 0≤(s:ℤ)*(PA s p:ℤ))
  have XD := mul_le_mul_of_nonneg_left LVD (by positivity : 0≤(s:ℤ)*(PD s p:ℤ))
  have Hmin : L≤N s l := N_tail_lower s (U p) (V p) l hr hU hV
  have Hmax : N s l≤s^l.length := N_upper s l
  have Hmin' : (L:ℤ)≤N s l := by exact_mod_cast Hmin
  have Hmax' : (N s l:ℤ)≤(s:ℤ)^l.length := by exact_mod_cast Hmax
  have eL := mul_le_mul_of_nonneg_left Hmin' (by positivity : 0≤(s:ℤ)*(E s p:ℤ))
  have eE : 0≤(s:ℤ)*(N s p:ℤ)*(E s l:ℤ) := by positivity
  have hF : f≤exterior s (U p+U l) (V p+V l) j := by
    apply floorF_sound s (U p+l.length*k) (V p) _ _ j (by omega) (by omega)
    simpa only [U_app,V_app] using hj
  have hf : f*(N s l:ℤ)≤exterior s (U p+U l) (V p+V l) j*(N s l:ℤ) :=
    mul_le_mul_of_nonneg_right hF (by positivity)
  have Hf : f*(if 0≤f then (L:ℤ) else (s:ℤ)^l.length)≤
      exterior s (U p+U l) (V p+V l) j*(N s l:ℤ) := by
    by_cases h : 0≤f
    · rw [if_pos h]
      exact (mul_le_mul_of_nonneg_left Hmin' h).trans hf
    · rw [if_neg h]
      exact (mul_le_mul_of_nonpos_left Hmax' (le_of_not_ge h)).trans hf
  have nF := mul_le_mul_of_nonneg_left Hf (by positivity : 0≤(N s p:ℤ))
  unfold tightLower scaledScore
  simp only [List.length_append,U_app,V_app,PA_app,PD_app,N_app,E_app,
    Nat.cast_add,Nat.cast_mul]
  change _ - _ + (s:ℤ)*(E s p:ℤ)*L+
    (N s p:ℤ)*f*(if 0≤f then (L:ℤ) else (s:ℤ)^l.length) ≤ _
  linarith only [XA,XD,eL,eE,nF]

#print axioms tightLower_sound
end XILONAI.FiniteTypeC
