import ExpScaled
import SplitAlgebra

namespace XilonCoeff
open XilonExp (D expL expU)

def qmin (a b c i j d : ℤ) : ℤ :=
  let den := a + b + 2*c
  let mid := b+c
  if i*den ≤ d*mid ∧ d*mid ≤ j*den then (a*b-c*c)/(den*D*D)
  else
    let k := if d*mid < i*den then i else j
    (a*k*k + b*(d-k)^2 - 2*c*k*(d-k))/(d*d*D*D)

def quad (a b c r : ℝ) : ℝ := a*r^2 + b*(1-r)^2 - 2*c*r*(1-r)

private theorem floor_le (a b : ℤ) (hb : 0 < b) :
    (↑(a / b) : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem square_diff (a b c r t : ℝ) :
    (a+b+2*c)*(quad a b c r - quad a b c t) =
       ((a+b+2*c)*r-(b+c))^2 - ((a+b+2*c)*t-(b+c))^2 := by
  unfold quad
  ring

private theorem floor_endpoint (a b c k d : ℤ) (hd : 0 < d) :
    (((a*k*k+b*(d-k)^2-2*c*k*(d-k))/(d*d*D*D) : ℤ) : ℝ) ≤
    quad a b c ((k : ℝ)/d) / (D : ℝ)^2 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hDI : (0 : ℤ) < (D : ℤ) := by norm_num [D]
  refine (floor_le _ _ (mul_pos (mul_pos (mul_pos hd hd) hDI) hDI)).trans_eq ?_
  push_cast
  unfold quad
  field_simp [hdR.ne', hD.ne']

/-- All three branches of the integer minimizer safely round down,
    even for a negative numerator. The coefficients have scale D³,
    and the returned integer has scale D. -/
theorem qmin_sound (a b c i j d : ℤ) (hd : 0 < d) (hden : 0 < a+b+2*c)
    (r : ℝ) (hrl : (i : ℝ)/d ≤ r) (hrh : r ≤ (j : ℝ)/d) :
    (qmin a b c i j d : ℝ) ≤ quad a b c r / (D : ℝ)^2 := by
  let den : ℝ := a+b+2*c
  let mid : ℝ := b+c
  have hp : 0 < den := by dsimp [den]; exact_mod_cast hden
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hDI : (0 : ℤ) < (D : ℤ) := by norm_num [D]
  unfold qmin
  dsimp only
  split
  · refine (floor_le _ _ (mul_pos (mul_pos hden hDI) hDI)).trans ?_
    push_cast
    change ((a : ℝ)*b-c*c)/(den*D*D) ≤ quad a b c r / (D : ℝ)^2
    have hh : (a : ℝ)*b-c*c ≤ den * quad a b c r := by
      have hh' : den * quad a b c r - ((a : ℝ)*b-c*c) = (den*r-mid)^2 := by
        dsimp [den, mid, quad]; ring
      linarith only [hh', sq_nonneg (den*r-mid)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    convert mul_le_mul_of_nonneg_right hh (show 0 ≤ (D : ℝ)^2 by positivity) using 1; ring
  · rename_i hnot
    split
    · rename_i hl
      refine (floor_endpoint a b c i d hd).trans ?_
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hl' : (d : ℝ)*mid < i*den := by dsimp [mid,den]; exact_mod_cast hl
      have hx : 0 ≤ den*((i : ℝ)/d)-mid := by
        rw [← mul_div_assoc, sub_nonneg]
        apply (le_div_iff₀ hdR).2
        linarith only [hl']
      have hy : den*((i : ℝ)/d)-mid ≤ den*r-mid :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hrl hp.le) _
      have hsq := pow_le_pow_left₀ hx hy 2
      have he := square_diff a b c r ((i : ℝ)/d)
      change den * (quad a b c r - quad a b c ((i : ℝ)/d)) =
        (den*r-mid)^2 - (den*((i : ℝ)/d)-mid)^2 at he
      apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right (by linarith only [he, hsq]) hp
    · rename_i hl
      refine (floor_endpoint a b c j d hd).trans ?_
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hh : j*(a+b+2*c) < d*(b+c) := by omega
      have hh' : (j : ℝ)*den < d*mid := by dsimp [mid,den]; exact_mod_cast hh
      have hx : 0 ≤ mid - den*((j : ℝ)/d) := by
        rw [← mul_div_assoc, sub_nonneg]
        apply (div_le_iff₀ hdR).2
        linarith only [hh']
      have hy : mid-den*((j : ℝ)/d) ≤ mid-den*r :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hrh hp.le) _
      have hsq := pow_le_pow_left₀ hx hy 2
      have he := square_diff a b c r ((j : ℝ)/d)
      change den * (quad a b c r - quad a b c ((j : ℝ)/d)) =
        (den*r-mid)^2 - (den*((j : ℝ)/d)-mid)^2 at he
      apply sub_nonneg.mp
      have flip (x y : ℝ) : (x-y)^2 = (y-x)^2 := by ring
      rw [flip mid (den*r), flip mid (den*((j : ℝ)/d))] at hsq
      exact nonneg_of_mul_nonneg_right (by linarith only [he, hsq]) hp

#print axioms qmin_sound

def corner (x y n i j d : ℤ) : ℤ :=
  qmin (x*(D-y)*D) (y*(D-x)*D) ((D-n)*x*y) i j d

abbrev q := XILONAI.SplitAlgebra.q (R := ℝ)

/-- The minimizer output is a lower bound for the unscaled polynomial. -/
theorem corner_sound (x y n i j d : ℤ) (hd : 0 < d)
    (hx : 0 < x) (hx' : x < (D : ℤ)) (hy : 0 < y) (hy' : y < (D : ℤ))
    (hn : n ≤ (D : ℤ)) (r : ℝ) (hrl : (i : ℝ)/d ≤ r) (hrh : r ≤ (j : ℝ)/d) :
    (corner x y n i j d : ℝ)/(D : ℝ) ≤
    q ((x : ℝ)/D) ((y : ℝ)/D) ((n : ℝ)/D) r := by
  let a := x*((D : ℤ)-y)*D
  let b := y*((D : ℤ)-x)*D
  let c := ((D : ℤ)-n)*x*y
  have hdI : (0 : ℤ) < (D : ℤ) := by norm_num [D]
  have ha : 0 < a := mul_pos (mul_pos hx (sub_pos.mpr hy')) hdI
  have hb : 0 < b := mul_pos (mul_pos hy (sub_pos.mpr hx')) hdI
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) hx.le) hy.le
  have hden : 0 < a+b+2*c := by linarith
  have hh := qmin_sound a b c i j d hd hden r hrl hrh
  have hdR : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have eq :
      quad a b c r / (D : ℝ)^2 / (D : ℝ) =
      q ((x : ℝ)/D) ((y : ℝ)/D) ((n : ℝ)/D) r := by
    dsimp [a,b,c,quad,q,XILONAI.SplitAlgebra.q]
    push_cast
    field_simp [hdR.ne']
  exact (div_le_div_of_nonneg_right hh hdR.le).trans_eq eq

/-- All four integer corner bounds certify the entire continuous rectangle,
    including an improved (larger) collision-free factor. -/
theorem box_sound (xl xu yl yu n i j d v : ℤ) (hd : 0 < d)
    (hxl : 0 < xl) (hxu : xu < (D : ℤ)) (hxx : xl ≤ xu)
    (hyl : 0 < yl) (hyu : yu < (D : ℤ)) (hyy : yl ≤ yu) (hn : n ≤ (D : ℤ))
    (x y n' r : ℝ) (hx₁ : (xl : ℝ)/D ≤ x) (hx₂ : x ≤ (xu : ℝ)/D)
    (hy₁ : (yl : ℝ)/D ≤ y) (hy₂ : y ≤ (yu : ℝ)/D)
    (hn' : (n : ℝ)/D ≤ n') (hr₁ : (i : ℝ)/d ≤ r) (hr₂ : r ≤ (j : ℝ)/d)
    (hr₀ : 0 ≤ r) (hr₃ : r ≤ 1)
    (hll : v ≤ corner xl yl n i j d) (hlu : v ≤ corner xl yu n i j d)
    (hul : v ≤ corner xu yl n i j d) (huu : v ≤ corner xu yu n i j d) :
    (v : ℝ)/(D : ℝ) ≤ q x y n' r := by
  have hdR : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have h (u w : ℤ) (hh : v ≤ corner u w n i j d)
      (hu₀ : 0 < u) (hu₁ : u < (D : ℤ)) (hw₀ : 0 < w) (hw₁ : w < (D : ℤ)) :
      (v : ℝ)/D ≤ q ((u : ℝ)/D) ((w : ℝ)/D) ((n : ℝ)/D) r :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hh) hdR.le).trans
      (corner_sound u w n i j d hd hu₀ hu₁ hw₀ hw₁ hn r hr₁ hr₂)
  apply le_trans (XILONAI.SplitAlgebra.rectangle_contains_no_lower_value hx₁ hx₂ hy₁ hy₂
    (h xl yl hll hxl (hxx.trans_lt hxu) hyl (hyy.trans_lt hyu))
    (h xl yu hlu hxl (hxx.trans_lt hxu) (hyl.trans_le hyy) hyu)
    (h xu yl hul (hxl.trans_le hxx) hxu hyl (hyy.trans_lt hyu))
    (h xu yu huu (hxl.trans_le hxx) hxu (hyl.trans_le hyy) hyu))
  apply XILONAI.SplitAlgebra.zero_collision_monotone _ _ _ _ _
    (le_trans (div_nonneg (by exact_mod_cast hxl.le) hdR.le) hx₁)
    (le_trans (div_nonneg (by exact_mod_cast hyl.le) hdR.le) hy₁) hr₀ hr₃ hn'

#print axioms corner_sound
#print axioms box_sound

/-- The extra floor used in XL and YL is outward even after multiplication. -/
theorem scaled_product_sound (a b : ℤ) (x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : (a : ℝ)/D ≤ x) (hy : (b : ℝ)/D ≤ y) :
    (((a*b/(D : ℤ) : ℤ) : ℝ)/(D : ℝ)) ≤ x*y := by
  have hdI : (0 : ℤ) < (D : ℤ) := by norm_num [D]
  have hdR : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have haR : (0 : ℝ) ≤ (a : ℝ)/D := div_nonneg (by exact_mod_cast ha) hdR.le
  have hbR : (0 : ℝ) ≤ (b : ℝ)/D := div_nonneg (by exact_mod_cast hb) hdR.le
  have h := div_le_div_of_nonneg_right (floor_le (a*b) D hdI) hdR.le
  push_cast at h
  have he : (((a : ℝ)*b)/D)/D = ((a : ℝ)/D)*((b : ℝ)/D) := by ring
  exact h.trans (he ▸ mul_le_mul hx hy hbR (haR.trans hx))

#print axioms scaled_product_sound

def a0 : ℚ := 16/25
def delta : ℚ := 3/4

def el (x : ℚ) : ℤ := expL x.num x.den
def eu (x : ℚ) : ℤ := expU x.num x.den
def gridFloor (x : ℚ) : ℤ := x.num / x.den
def safeArg (x : ℚ) : Bool := -4 ≤ x && x ≤ 4

def estimate (l u : ℚ) (ratios : ℕ := 16) : Except String ℚ := do
  unless 0 ≤ l && l ≤ u && u ≤ delta do throw "invalid mass interval"
  let g := (List.range 16).foldl (fun s j => s + u^j/(j+1 : ℕ)) (0 : ℚ) +
    u^16/(17*(1-u))
  unless safeArg (-g) && safeArg (-a0*g) do throw "base outside certified domain"
  let base := min (el (-g)) (gridFloor (a0 * el (-a0*g)))
  let t := (u/(2-u))^2
  let btheta := (2-l)*u/(2-u)^2
  let argn := -btheta*(1+t/(2*(1-t)))
  unless safeArg argn do throw "collision-free argument outside certified domain"
  let n := el argn
  unless n ≤ (D : ℤ) do throw "invalid collision-free factor"
  let d : ℤ := 2*ratios
  let mut best : ℤ := D
  for i0 in List.range ratios do
    let i : ℤ := i0
    let r : ℚ := (i : ℚ)/d
    let R : ℚ := ((i+1 : ℤ) : ℚ)/d
    unless safeArg (g*l*r) && safeArg (u*R-1) && safeArg (g*l*(1-R)) &&
      safeArg (u*(1-r)-1) do throw "corner outside certified domain"
    let xl := base * el (g*l*r) / D
    let xu := eu (u*R-1)
    let yl := base * el (g*l*(1-R)) / D
    let yu := eu (u*(1-r)-1)
    unless 0 < xl && xl ≤ xu && xu < (D : ℤ) && 0 < yl && yl ≤ yu && yu < (D : ℤ) do
      throw "invalid exponential enclosure"
    for x in [xl,xu] do
      for y in [yl,yu] do
        let a := x*((D : ℤ)-y)*D
        let b := y*((D : ℤ)-x)*D
        let c := ((D : ℤ)-n)*x*y
        unless 0 < a+b+2*c do throw "nonpositive quadratic leading coefficient"
        best := min best (corner x y n i (i+1) d)
  return (best : ℚ)/(4*(D : ℚ))

def tree (lo : ℚ) (families : ℕ) (boxes : ℕ := 32) (gens : ℕ := 9) : Except String ℚ := do
  unless 0 < lo && lo < delta do throw "invalid tree mass"
  let mut best : ℚ := 1
  for i in List.range boxes do
    let l := lo+(delta-lo)*(i : ℚ)/boxes
    let u := lo+(delta-lo)*((i+1 : ℕ) : ℚ)/boxes
    let mut total : ℚ := 0
    for j in List.range gens do
      let w : ℕ := 2^j
      let c ← estimate (l/w) (u/w)
      unless 0 < c do throw "nonpositive gain"
      total := total+c/w
    best := min best ((families : ℚ)*l*l*total)
  return best
end XilonCoeff
