import RestoreProfiles
namespace XILONAI.FiniteTypeC
set_option autoImplicit false

def pairScore (s : ℕ) (p : Moment) : ℤ :=
  (s:ℤ)*((s:ℤ)^(p.len+2)-(s:ℤ)*p.a*p.pa-(s:ℤ)*p.b*p.pd+
    (p.a:ℤ)*p.b*p.neutral)+(p.a:ℤ)*p.b*p.mixed

def pairThreshold (s : ℕ) : ℤ := (s:ℤ)*limit s

def pairLower (s r k : ℕ) (T : Cache) (p : Moment) : ℤ :=
  let L : ℤ := neutralMin s r p.a p.b
  let ab : ℤ := (p.a+r*k:ℕ)*p.b
  (s:ℤ)*((s:ℤ)^(p.len+r+2)-(s:ℤ)*(p.pa*query s (fun n a => balanced s n a) T.marg r p.a+
    p.pd*query s (fun n b => balanced s n b) T.marg r p.b)+ab*p.neutral*L)+ab*p.mixed*L

theorem pairLower_sound (s k : ℕ) (p l : List Row)
    (h₆ : 6≤s) (h₁₇ : s≤17) (hr : 0<l.length) (hrs : l.length≤s)
    (hk : ∀ x∈l,k≤x.u) (hu : U (p++l)≤s) (hv : V (p++l)≤s) :
    pairLower s l.length k (cache s) (moment s p) ≤ pairScore s (moment s (p++l)) := by
  let L := neutralMin s l.length (U p) (V p)
  let a := U p+U l
  let b := V p+V l
  let c := U p+l.length*k
  have ha : a≤s := by simpa only [a,U_app] using hu
  have hb : b≤s := by simpa only [b,V_app] using hv
  have hc : c≤a := by
    have H := sum_U_lower l k hk
    dsimp [c,a]
    rw [Nat.mul_comm] at H
    exact Nat.add_le_add_left H _
  have MA : a*PA s l ≤ balanced s l.length (U p) := by
    apply le_trans _ (balanced_sound s l.length (U p) h₆ h₁₇ hrs (by dsimp [a] at ha; omega))
    simpa [U,PA,product,List.map_map,Function.comp_def,a] using
      marginal_sound s (U p) (l.map Row.u) ha
  have MB : b*PD s l ≤ balanced s l.length (V p) := by
    apply le_trans _ (balanced_sound s l.length (V p) h₆ h₁₇ hrs (by dsimp [b] at hb; omega))
    simpa [V,PD,product,List.map_map,Function.comp_def,b] using
      marginal_sound s (V p) (l.map Row.v) hb
  have HN : L≤N s l := N_tail_lower s (U p) (V p) l hr ha hb
  have H : c*V p*L≤a*b*N s l := by
    exact Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.le_add_right ..)) HN
  have KA := Nat.mul_le_mul_left (PA s p) MA
  have KB := Nat.mul_le_mul_left (PD s p) MB
  have KN := Nat.mul_le_mul_left (N s p) H
  have KE := Nat.mul_le_mul_left (E s p) H
  have KA' : (PA s p:ℤ)*a*PA s l≤(PA s p:ℤ)*balanced s l.length (U p) := by
    rw [mul_assoc]; exact_mod_cast KA
  have KB' : (PD s p:ℤ)*b*PD s l≤(PD s p:ℤ)*balanced s l.length (V p) := by
    rw [mul_assoc]; exact_mod_cast KB
  have KN' : (c:ℤ)*V p*N s p*L≤(a:ℤ)*b*(N s p*N s l) := by
    have hh : (N s p:ℤ)*(c*V p*L)≤(N s p:ℤ)*(a*b*N s l) := by exact_mod_cast KN
    convert hh using 1 <;> ring
  have KE' : (c:ℤ)*V p*E s p*L≤(a:ℤ)*b*(E s p*N s l+N s p*E s l) := by
    have hh : (E s p:ℤ)*(c*V p*L)≤(E s p:ℤ)*(a*b*N s l) := by exact_mod_cast KE
    have hk : 0≤(a:ℤ)*b*N s p*E s l := by positivity
    linarith only [hh,hk]
  have HA := mul_le_mul_of_nonneg_left KA' (by positivity : 0≤(s:ℤ))
  have HB := mul_le_mul_of_nonneg_left KB' (by positivity : 0≤(s:ℤ))
  have HC := mul_le_mul_of_nonneg_left (show
      (s:ℤ)^(p.length+l.length+2)-(s:ℤ)*((PA s p:ℤ)*balanced s l.length (U p)+
        (PD s p:ℤ)*balanced s l.length (V p))+(c:ℤ)*V p*N s p*L ≤
      (s:ℤ)^(p.length+l.length+2)-(s:ℤ)*a*(PA s p*PA s l)-
        (s:ℤ)*b*(PD s p*PD s l)+(a:ℤ)*b*(N s p*N s l) by
           linarith only [HA,HB,KN']) (by positivity : 0≤(s:ℤ))
  simp only [pairLower,pairScore,moment,cache,query_table,List.length_append,U_app,V_app,PA_app,PD_app,N_app,E_app,Nat.cast_mul]
  change _+(c:ℤ)*V p*E s p*L≤_+(a:ℤ)*b*(↑(E s p*N s l+N s p*E s l))
  dsimp [a,b,c,L] at HC KE' ⊢
  push_cast
  push_cast at HC KE'
  linarith only [HC,KE']

#print axioms pairLower_sound
end XILONAI.FiniteTypeC
