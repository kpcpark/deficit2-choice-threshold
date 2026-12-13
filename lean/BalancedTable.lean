import PrefixSound

namespace XILONAI.FiniteTypeC

def balanced (s r a : ℕ) : ℕ :=
  if r=0 then a else
    ((List.range (s-a+1)).map fun d =>
      let q := d/r
      let k := d%r
      (a+d)*(s-q)^(r-k)*(s-q-1)^k).foldr max 0

def tableStepOK (s r a : ℕ) : Bool :=
  (List.range (s-a+1)).all fun x => decide ((s-x)*balanced s r (a+x) ≤ balanced s (r+1) a)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Only the local recurrence of a compact table is checked. No theorem
about the convexity of integer partitions is trusted by this verifier. -/
theorem checked_table :
    ∀ (si : Fin 12) (ri ai : Fin 18),
    let s := 6+si.val
    if ri.val<s ∧ ai.val≤s then tableStepOK s ri.val ai.val=true else True := by
  native_decide

theorem balanced_sound (s r a : ℕ) (h₆ : 6≤s) (h₁₇ : s≤17)
    (hr : r≤s) (ha : a≤s) : marginal s r a ≤ balanced s r a := by
  induction r generalizing a with
  | zero => simp [marginal,balanced]
  | succ r ih =>
    let si : Fin 12 := ⟨s-6,by omega⟩
    let ri : Fin 18 := ⟨r,by omega⟩
    let ai : Fin 18 := ⟨a,by omega⟩
    have H := checked_table si ri ai
    dsimp [si,ri,ai] at H
    rw [show 6+(s-6)=s by omega,if_pos (show r<s ∧ a≤s by omega)] at H
    have bound (z : ℕ) (hz : z ∈ (List.range (s-a+1)).map (fun u => (s-u)*marginal s r (a+u))) :
        z≤balanced s (r+1) a := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      have huu := List.mem_range.mp hu
      have h := ih (a+u) (by omega) (by omega)
      have hh := List.all_eq_true.mp H u hu
      exact (Nat.mul_le_mul_left _ h).trans (of_decide_eq_true hh)
    have fold_bound (l : List ℕ) (h : ∀ z∈l,z≤balanced s (r+1) a) :
        l.foldr max 0≤balanced s (r+1) a := by
      induction l with
      | nil => simp
      | cons z l ih =>
        exact max_le (h z (by simp)) (ih (fun k hk => h k (by simp [hk])))
    exact fold_bound _ bound

def prefixLowerFast (s : ℕ) (p : List Row) (r : ℕ) : ℤ :=
  let f := floorF s (U p) (V p)
  let L := neutralMin s r (U p) (V p)
  (s:ℤ)^(p.length+r+2) -
    (s:ℤ)*((PA s p:ℤ)*balanced s r (U p) + (PD s p:ℤ)*balanced s r (V p)) +
    (s:ℤ)*(E s p:ℤ)*L +
    (N s p:ℤ)*f*(if 0≤f then (L:ℤ) else (s:ℤ)^r)

theorem fast_le_prefix (s : ℕ) (p : List Row) (r : ℕ)
    (h₆ : 6≤s) (h₁₇ : s≤17) (hr : r≤s) (hu : U p≤s) (hv : V p≤s) :
    prefixLowerFast s p r≤prefixLower s p r := by
  have H : (marginal s r (U p):ℤ)≤balanced s r (U p) := by
    exact_mod_cast balanced_sound s r (U p) h₆ h₁₇ hr hu
  have J : (marginal s r (V p):ℤ)≤balanced s r (V p) := by
    exact_mod_cast balanced_sound s r (V p) h₆ h₁₇ hr hv
  have A := mul_le_mul_of_nonneg_left H (by positivity : 0≤(PA s p:ℤ))
  have D := mul_le_mul_of_nonneg_left J (by positivity : 0≤(PD s p:ℤ))
  have HH := mul_le_mul_of_nonneg_left (add_le_add A D) (by positivity : 0≤(s:ℤ))
  unfold prefixLowerFast prefixLower
  linarith only [HH]

theorem prune_fast_sound (s j : ℕ) (p l : List Row) (h₆ : 6≤s) (h₁₇ : s≤17)
    (hr : 0<l.length) (hrs : l.length≤s)
    (hu : U (p++l)≤s) (hv : V (p++l)≤s) (hj : j≤s-max (U (p++l)) (V (p++l)))
    (Q : ℤ) (h : Q < prefixLowerFast s p l.length) :
    Q < scaledScore s j (p++l) := by
  have hu' : U p≤s := by rw [U_app] at hu; omega
  have hv' : V p≤s := by rw [V_app] at hv; omega
  exact h.trans_le ((fast_le_prefix s p l.length h₆ h₁₇ hrs hu' hv').trans
    (prefixLower_sound s j p l hr hu hv hj))

#print axioms balanced_sound
#print axioms prune_fast_sound
end XILONAI.FiniteTypeC
