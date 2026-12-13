import OverlapAll

namespace XilonLow
open Finset XilonDispersed

private theorem at_most_three (n : ℕ) (h : pairs n ≤ 3) : n≤3 := by
  by_contra! hh
  have hn : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hh
  have H := mul_nonneg (show (0:ℝ)≤(n:ℝ)-4 by linarith only [hn])
    (show (0:ℝ) ≤ (n:ℝ) by positivity)
  unfold pairs at h
  nlinarith only [H,h,hn]

theorem pair_count (m n : ℕ) (h : pairs m+pairs n≤3) :
    m≤3 ∧ n≤3 ∧ m+n≤4 := by
  have hm := at_most_three m (by linarith only [h,pairs_nonneg n])
  have hn := at_most_three n (by linarith only [h,pairs_nonneg m])
  let i : Fin 4 := ⟨m,by omega⟩
  let j : Fin 4 := ⟨n,by omega⟩
  have HH : ∀ i j : Fin 4,
      (i.val:ℚ)*((i.val:ℚ)-1)/2+(j.val:ℚ)*((j.val:ℚ)-1)/2 ≤ 3 → i.val+j.val≤4 := by
    decide +kernel
  have hq : (i.val:ℚ)*((i.val:ℚ)-1)/2+(j.val:ℚ)*((j.val:ℚ)-1)/2 ≤ 3 := by
    apply (Rat.cast_le (K:=ℝ)).1
    push_cast
    exact h
  exact ⟨hm,hn,HH i j hq⟩

theorem energy_counts {ι : Type*} [DecidableEq ι] (I : Finset ι) (u v : ι → ℕ) (d e : ℕ)
    (hH : energy I u v d e ≤ 3) :
    d+e≤4 ∧ ∀ i ∈ I, u i+v i≤4 := by
  have hp (w : ι → ℕ) : 0 ≤ ∑ j ∈ I,pairs (w j) :=
    sum_nonneg fun _ _ => pairs_nonneg _
  have hde : pairs d+pairs e≤3 := by unfold energy at hH; linarith only [hH,hp u,hp v]
  refine ⟨(pair_count d e hde).2.2, fun i hi => ?_⟩
  have hu := single_le_sum (f := fun j => pairs (u j)) (fun j _ => pairs_nonneg (u j)) hi
  have hv := single_le_sum (f := fun j => pairs (v j)) (fun j _ => pairs_nonneg (v j)) hi
  have hb : pairs (u i)+pairs (v i)≤3 := by
    unfold energy at hH
    linarith only [hu,hv,hH,pairs_nonneg d,pairs_nonneg e]
  exact (pair_count (u i) (v i) hb).2.2

#print axioms pair_count
#print axioms energy_counts
end XilonLow
