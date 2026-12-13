import RowMoments
import LowProfileClosure

namespace XILONAI.LowCollision
open Finset XilonOverlap XilonDispersed XilonGrid

variable {ι : Type*} [DecidableEq ι]

theorem canonical_no_truncate (s : ℕ) (hs : 3≤s) :
    2*(s-1)^s ≤ s^s+(s-2)^s+s*(s-2)^(s-2) := by
  let S : ℝ := s
  have H : (3:ℝ) ≤ S := by dsimp [S]; exact_mod_cast hs
  have mid (a b : ℝ) (hb : 0 ≤ b) (ha : b ≤ a) (n : ℕ) :
      2*((a+b)/2)^n ≤ a^n+b^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hh := mul_le_mul_of_nonneg_right ih (show 0≤(a+b)/2 by linarith)
      have hd := mul_nonneg (sub_nonneg.mpr ha)
        (sub_nonneg.mpr (pow_le_pow_left₀ hb ha n))
      simp only [pow_succ]
      linarith only [hh,hd]
  have hh := mid S (S-2) (by linarith) (by linarith) s
  rw [show (S+(S-2))/2 = S-1 by ring] at hh
  have hc : ((2*(s-1)^s:ℕ):ℝ) ≤ ((s^s+(s-2)^s:ℕ):ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1≤s),Nat.cast_sub (by omega : 2≤s)]
    exact hh
  have hn : 2*(s-1)^s ≤ s^s+(s-2)^s := by exact_mod_cast hc
  omega

private theorem regular_marginal (I : Finset ι) (u v : ι → ℕ) (s : ℝ) :
    let Q := I.filter fun i => (u i,v i) = (1,1)
    let R := I.filter fun i => (u i,v i) ≠ (1,1)
    let x := fun i => (u i:ℝ)/s
    XilonLocal.P I x = XilonLocal.P R x * (1-1/s)^Q.card := by
  intro Q R x
  have huw : R ∪ Q = I := by
    ext i
    simp only [mem_union,R,Q,mem_filter]
    tauto
  have hdis : Disjoint R Q := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hQ (i : ι) (hi : i ∈ Q) : 1-x i = 1-1/s := by
    have H : u i = 1 := congrArg Prod.fst (Finset.mem_filter.mp hi).2
    simp [x,H]
  unfold XilonLocal.P
  rw [←huw,Finset.prod_union hdis,Finset.prod_congr rfl hQ,prod_const]

private theorem regular_marginal_right (I : Finset ι) (u v : ι → ℕ) (s : ℝ) :
    let Q := I.filter fun i => (u i,v i) = (1,1)
    let R := I.filter fun i => (u i,v i) ≠ (1,1)
    let y := fun i => (v i:ℝ)/s
    XilonLocal.P I y = XilonLocal.P R y * (1-1/s)^Q.card := by
  have h (i : ι) : (v i,u i) = (1,1) ↔ (u i,v i) = (1,1) := by
    simp [and_comm]
  have hn (i : ι) : (v i,u i) ≠ (1,1) ↔ (u i,v i) ≠ (1,1) := not_congr (h i)
  simpa only [h,hn] using regular_marginal I v u s

private theorem algebra_gap (s m : ℕ) (r : List Row) (d e : ℕ)
    (hm : m+r.length=s) (hm₀ : 0<m) (hs : 3≤s) :
    let S : ℝ := s
    let f := 1-1/S
    let q := 1-2/S
    let N := lintProd S r joined
    (1-(1-d/S)*(lintProd S r Prod.fst/S^r.length*f^m)-
        (1-e/S)*(lintProd S r Prod.snd/S^r.length*f^m) +
        ((1-d/S)*(1-e/S))*(N/S^r.length*q^m) +
        (erasedSum S [] r/S^(r.length+1)*q^m +
          N/S^r.length*(m:ℝ)*(1/S)^2*q^(m-1))) -
      (normalizedCanonical s : ℝ) =
      aScaled S d e r * f^s + bScaled S d e r * q^s := by
  intro S f q N
  have hsR : (3:ℝ) ≤ S := by dsimp [S]; exact_mod_cast hs
  have hs₀ : 0 < S := by linarith
  have hs₁ : 0 < S-1 := by linarith
  have hs₂ : 0 < S-2 := by linarith
  have hq : q = (S-2)/S := by dsimp [q]; field_simp
  have hf : f = (S-1)/S := by dsimp [f]; field_simp
  have hq₀ : q ≠ 0 := by rw [hq]; positivity
  have hex : q^(m-1) = q^m/q := by
    rw [pow_sub₀ _ hq₀ (by omega : 1≤m),pow_one,div_eq_mul_inv]
  have hmr : (m:ℝ) + (r.length:ℝ) = S := by dsimp [S]; exact_mod_cast hm
  have hcan := XilonEnvelope.normalized_identity s hs (canonical_no_truncate s hs)
  change (normalizedCanonical s : ℝ) =
    1-2*f^s+(1-2*(1/S))^s*(1+(1/S)/(1-2*(1/S))^2) at hcan
  rw [mul_one_div] at hcan
  change (normalizedCanonical s : ℝ) = 1-2*f^s+q^s*(1+(1/S)/q^2) at hcan
  rw [hcan,hex,←hm,pow_add f,pow_add q]
  unfold aScaled bScaled
  simp only [←show N = lintProd S r (fun row => row.1+row.2) from rfl, pow_succ]
  rw [show (m:ℝ) = S-r.length by linarith, hq,hf]
  simp only [div_pow]
  field_simp [hs₀.ne',hs₁.ne',hs₂.ne']
  ring

theorem weight_gap_exact (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hc : I.card=s) (hs : 3≤s)
    (hreg : (I.filter fun i => (u i,v i)=(1,1)).Nonempty) :
    let S : ℝ := s
    let r := sorted (irregularRows I u v)
    weight I (fun i => (u i:ℝ)/S) (fun i => (v i:ℝ)/S) (fun _ => 0)
      (1-d/S) (1-e/S) 0 - (normalizedCanonical s : ℝ) =
      aScaled S d e r * (1-1/S)^s + bScaled S d e r * (1-2/S)^s := by
  intro S r
  let Q := I.filter fun i => (u i,v i) = (1,1)
  let R := I.filter fun i => (u i,v i) ≠ (1,1)
  let x := fun i => (u i:ℝ)/S
  let y := fun i => (v i:ℝ)/S
  let g : ι → ℝ := fun _ => 0
  let uv := fun i => (u i,v i)
  have hc' : R.card+Q.card=s := by
    rw [←hc]
    simpa only [R,Q,not_not] using Finset.card_filter_add_card_filter_not (s := I) (p := fun i => (u i,v i) ≠ (1,1))
  have hR : r.length=R.card := by
    dsimp [r,irregularRows,R]
    rw [(sorted_perm _).length_eq,List.length_map,Finset.length_toList]
  have hp : r.Perm (R.toList.map uv) := sorted_perm _
  have s₀ : S ≠ 0 := by dsimp [S]; positivity
  have hL : XilonLocal.P R x = lintProd S r Prod.fst/S^R.card := by
    rw [lintProd_perm S hp,←finite_row_prod R uv Prod.fst S s₀]
    rfl
  have hM : XilonLocal.P R y = lintProd S r Prod.snd/S^R.card := by
    rw [lintProd_perm S hp,←finite_row_prod R uv Prod.snd S s₀]
    rfl
  have hN : P0 R x y g = lintProd S r joined/S^R.card := by
    rw [lintProd_perm S hp,←finite_row_prod R uv joined S s₀]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [rho,x,y,g,joined,uv,Nat.cast_add,add_zero]
    ring
  have hE : E R x y g = erasedSum S [] r/S^(R.card+1) := by
    rw [finite_row_E R u v S s₀,erased_to_raw,show lintProd S [] joined = 1 by rfl,
      one_mul,rawE_perm S hp]
  change weight I x y g (1-d/S) (1-e/S) 0 - (normalizedCanonical s : ℝ) = _
  unfold weight tail C
  rw [regular_marginal I u v S, regular_marginal_right I u v S, (regular_factor I u v S).1,
    (regular_factor I u v S).2]
  rw [hL,hM,hN,hE,←hR]
  simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero]
  have h := algebra_gap s Q.card r d e (by omega) (Finset.card_pos.mpr hreg) hs
  convert h using 1; ring

#print axioms weight_gap_exact
end XILONAI.LowCollision
