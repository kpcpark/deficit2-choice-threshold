import HeavyRoute

namespace XILONAI.PositiveSource
open Finset XilonLocal
variable {ι : Type*} [DecidableEq ι]

theorem other_product_nondecreasing (R : XilonGreedy.Run ι) (x : ι → ℝ)
    (t : ℕ) (j : ι) (hj : j ∈ R.active t) (hjp : j≠R.pick t)
    (hx : ∀ i∈R.active t, x i≤1)
    (hxl : x (R.left t)=x (R.pick t)/2)
    (hxr : x (R.right t)=x (R.pick t)/2) :
    P ((R.active t).erase j) x ≤ P ((R.active (t+1)).erase j) x := by
  let I := ((R.active t).erase (R.pick t)).erase j
  have hp : R.pick t ∉ I := fun h =>
    (notMem_erase _ _) (mem_of_mem_erase h)
  have hlo : R.left t ≠ j := fun h => R.freshLeft t (h.symm ▸ hj)
  have hro : R.right t ≠ j := fun h => R.freshRight t (h.symm ▸ hj)
  have hn : R.right t ∉ I := fun h => R.freshRight t (mem_of_mem_erase (mem_of_mem_erase h))
  have hl : R.left t ∉ insert (R.right t) I := fun h => (mem_insert.mp h).elim
    (R.distinct t) (fun hi => R.freshLeft t (mem_of_mem_erase (mem_of_mem_erase hi)))
  have he : insert (R.pick t) I = (R.active t).erase j := by
    unfold I
    rw [Finset.erase_right_comm]
    exact insert_erase (mem_erase.mpr ⟨hjp.symm,R.selected t⟩)
  have he' : (R.active (t+1)).erase j = insert (R.left t) (insert (R.right t) I) := by
    rw [R.step,erase_insert_of_ne hlo,erase_insert_of_ne hro]
  have hP : 0≤P I x := prod_nonneg (fun i hi => sub_nonneg.mpr (hx i (mem_of_mem_erase (mem_of_mem_erase hi))))
  unfold P at *
  rw [←he,he',prod_insert hp,prod_insert hl,prod_insert hn,hxl,hxr]
  have H := mul_le_mul_of_nonneg_right
    (show 1-x (R.pick t)≤(1-x (R.pick t)/2)*(1-x (R.pick t)/2) by
      nlinarith only [sq_nonneg (x (R.pick t))]) hP
  simpa only [mul_assoc] using H

theorem unlight_persists (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b : ℝ)
    (t : ℕ) (j : ι) (hj : j ∈ R.active t) (hjp : j≠R.pick t)
    (ha : 0≤a) (hb : 0≤b) (hx : ∀ i∈R.active t, x i≤1) (hy : ∀ i∈R.active t, y i≤1)
    (hxl : x (R.left t)=x (R.pick t)/2) (hxr : x (R.right t)=x (R.pick t)/2)
    (hyl : y (R.left t)=y (R.pick t)/2) (hyr : y (R.right t)=y (R.pick t)/2)
    (hu : 1<lightSum (R.active t) x y a b j) :
    j∈R.active (t+1) ∧ 1<lightSum (R.active (t+1)) x y a b j := by
  refine ⟨R.persists hj hjp,?_⟩
  have HX := mul_le_mul_of_nonneg_left (other_product_nondecreasing R x t j hj hjp hx hxl hxr) ha
  have HY := mul_le_mul_of_nonneg_left (other_product_nondecreasing R y t j hj hjp hy hyl hyr) hb
  exact hu.trans_le (add_le_add HX HY)

#print axioms unlight_persists
end XILONAI.PositiveSource
