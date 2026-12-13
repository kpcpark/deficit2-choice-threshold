import RegularFactor
namespace XILONAI.LowCollision
open Finset XilonOverlap

def joined (r : Row) : ℕ := r.1+r.2
def mass (r : Row) : ℝ := (r.1:ℝ)*r.2

@[simp] theorem lintProd_cons (s : ℝ) (x : Row) (t : List Row) (f : Row → ℕ) :
    lintProd s (x::t) f = (s-f x)*lintProd s t f := rfl
@[simp] theorem lintProd_app (s : ℝ) (a b : List Row) (f : Row → ℕ) :
    lintProd s (a++b) f = lintProd s a f * lintProd s b f := by simp [lintProd]

def rawE (s : ℝ) : List Row → ℝ
  | [] => 0
  | x :: t => mass x * lintProd s t joined + (s-joined x) * rawE s t

theorem erased_to_raw (s : ℝ) (p l : List Row) :
    erasedSum s p l = lintProd s p joined * rawE s l := by
  induction l generalizing p with
  | nil => simp [erasedSum, rawE]
  | cons x t ih =>
    cases x
    simp only [erasedSum, rawE, ih, lintProd_cons]
    simp only [mass, joined]
    unfold lintProd joined
    rw [List.map_append, List.prod_append]
    ring

theorem lintProd_perm (s : ℝ) {a b : List Row} (h : a.Perm b) (f : Row → ℕ) :
    lintProd s a f = lintProd s b f := (h.map _).prod_eq

theorem rawE_perm (s : ℝ) {a b : List Row} (h : a.Perm b) : rawE s a = rawE s b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [rawE, ih, lintProd_perm s h]
  | swap x y t => simp only [rawE,lintProd_cons]; ring
  | trans p q hp hq => exact hp.trans hq

variable {ι : Type*} [DecidableEq ι]

theorem toList_insert_perm (I : Finset ι) (i : ι) (hi : i ∉ I) :
    (insert i I).toList.Perm (i :: I.toList) := by
  apply Multiset.coe_eq_coe.mp
  change ↑(insert i I).toList = Multiset.cons i (↑I.toList)
  rw [Finset.coe_toList, Finset.coe_toList, Finset.insert_val_of_notMem hi]

theorem finite_row_prod (I : Finset ι) (uv : ι → Row) (f : Row → ℕ)
    (s : ℝ) (hs : s ≠ 0) :
    (∏ i ∈ I, (1-(f (uv i):ℝ)/s)) =
      lintProd s (I.toList.map uv) f / s^I.card := by
  have hh (i : ι) : 1-(f (uv i):ℝ)/s = (s-f (uv i))/s := by field_simp
  induction I using Finset.induction_on with
  | empty => simp [lintProd]
  | @insert i I hi ih =>
    have h := lintProd_perm s ((toList_insert_perm I i hi).map uv) f
    rw [Finset.prod_insert hi, ih, h, List.map_cons, lintProd_cons, Finset.card_insert_of_notMem hi,
      pow_succ, hh]
    field_simp

theorem finite_row_E (I : Finset ι) (u v : ι → ℕ) (s : ℝ) (hs : s ≠ 0) :
    let l := I.toList.map (fun i => (u i,v i))
    let x := fun i => (u i:ℝ)/s
    let y := fun i => (v i:ℝ)/s
    E I x y (fun _ => 0) = rawE s l / s^(I.card+1) := by
  intro l x y
  induction I using Finset.induction_on with
  | empty => simp [E,rawE,l]
  | @insert i I hi ih =>
    let uv := fun j => (u j,v j)
    change E (insert i I) x y (fun _ => 0) =
      rawE s ((insert i I).toList.map uv) / s^((insert i I).card+1)
    change E I x y (fun _ => 0) = rawE s (I.toList.map uv) / s^(I.card+1) at ih
    have hh := rawE_perm s ((toList_insert_perm I i hi).map uv)
    have hP : P0 I x y (fun _ => 0) = lintProd s (I.toList.map uv) joined / s^I.card := by
      rw [←finite_row_prod I uv joined s hs]
      apply Finset.prod_congr rfl
      intro j hj
      simp only [rho,x,y,joined,uv,Nat.cast_add,add_zero]
      ring
    rw [E_insert hi, ih, hP, hh, List.map_cons, rawE, Finset.card_insert_of_notMem hi,
      pow_succ, pow_succ]
    simp only [rho,pair,x,y,uv,joined,mass,sub_zero,add_zero,Nat.cast_add]
    field_simp
    ring

#print axioms erased_to_raw
#print axioms finite_row_prod
#print axioms finite_row_E
end XILONAI.LowCollision
