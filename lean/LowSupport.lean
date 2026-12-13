import LowCounts

namespace XilonLow
open Finset XilonDispersed

variable {ι : Type*} [DecidableEq ι]

theorem square_count (I : Finset ι) (u : ι → ℕ) (d s : ℕ)
    (hcard : I.card=s) (hs : d+∑ i ∈ I,u i=s) :
    (∑ i ∈ I,((u i:ℝ)-1)^2) = 2*(∑ i ∈ I,pairs (u i))+(d:ℝ) := by
  have H : (d:ℝ)+∑ i ∈ I,(u i:ℝ)=(s:ℝ) := by exact_mod_cast hs
  calc
    _ = ∑ i ∈ I,(2*pairs (u i)+(1-(u i:ℝ))) := by
      exact sum_congr rfl fun i _=> by unfold pairs; ring
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard]
      linarith only [H]

theorem nonregular_le_energy (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hcard : I.card=s) (hdu : d+∑ i ∈ I,u i=s) (hev : e+∑ i ∈ I,v i=s) :
    ((I.filter (fun i => (u i,v i) ≠ (1,1))).card : ℝ) ≤
      2*energy I u v d e+2 := by
  let J := I.filter (fun i => (u i,v i) ≠ (1,1))
  have hs : J⊆I := filter_subset _ _
  have one_sq (n : ℕ) (hn : n≠1) : (1:ℝ)≤((n:ℝ)-1)^2 := by
    cases n with
    | zero => norm_num
    | succ k =>
      have hk : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hk 2
      simpa using hh
  have bound : (J.card:ℝ) ≤ ∑ i ∈ I,(((u i:ℝ)-1)^2+((v i:ℝ)-1)^2) := by
    calc
      _ = ∑ _ ∈ J,(1:ℝ) := by simp
      _ ≤ ∑ i ∈ J,(((u i:ℝ)-1)^2+((v i:ℝ)-1)^2) := by
        apply sum_le_sum
        intro i hi
        have hn := (mem_filter.mp hi).2
        by_cases H : u i=1
        · have hv : v i≠1 := fun h=>hn (by rw [H,h])
          exact (one_sq _ hv).trans (by linarith only [sq_nonneg ((u i:ℝ)-1)])
        · exact (one_sq _ H).trans (by linarith only [sq_nonneg ((v i:ℝ)-1)])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun i _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [sum_add_distrib,square_count I u d s hcard hdu,square_count I v e s hcard hev] at bound
  unfold energy
  have hd : (d:ℝ)-2*pairs d≤1 := by unfold pairs; nlinarith only [sq_nonneg ((d:ℝ)-1)]
  have he : (e:ℝ)-2*pairs e≤1 := by unfold pairs; nlinarith only [sq_nonneg ((e:ℝ)-1)]
  nlinarith only [bound,hd,he]

theorem at_most_eight (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hcard : I.card=s) (hdu : d+∑ i ∈ I,u i=s) (hev : e+∑ i ∈ I,v i=s)
    (hH : energy I u v d e ≤ 3) : (I.filter fun i => (u i,v i)≠(1,1)).card≤8 := by
  have H := nonregular_le_energy I u v d e s hcard hdu hev
  exact_mod_cast (show ((I.filter fun i => (u i,v i)≠(1,1)).card:ℝ)≤8 by linarith only [H,hH])

#print axioms square_count
#print axioms at_most_eight
end XilonLow
