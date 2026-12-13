import DisjointBranch

namespace XilonOverlap
open Finset XilonDispersed XilonGrid
open scoped BigOperators

variable {ι : Type*}

private theorem slack_bound (I : Finset ι) (u : ι → ℕ) (d s M : ℕ)
    (hu : d+∑ i ∈ I,u i = s) (hd : d≤M) (hm : ∀ i ∈ I,u i≤M) :
    2*(pairs d+∑ i ∈ I,pairs (u i))+
      ((d:ℝ)*((M:ℝ)-(d:ℝ))+∑ i ∈ I,(u i:ℝ)*((M:ℝ)-(u i:ℝ))) =
      (s:ℝ)*((M:ℝ)-1) := by
  have single (n : ℕ) : 2*pairs n+(n:ℝ)*((M:ℝ)-(n:ℝ)) = (n:ℝ)*((M:ℝ)-1) := by
    unfold pairs
    ring
  have hs : (d:ℝ)+∑ i ∈ I,(u i:ℝ) = (s:ℝ) := by exact_mod_cast hu
  calc
    _ = (2*pairs d+(d:ℝ)*((M:ℝ)-(d:ℝ)))+
        ∑ i ∈ I,(2*pairs (u i)+(u i:ℝ)*((M:ℝ)-(u i:ℝ))) := by
          rw [sum_add_distrib,← mul_sum]
          ring
    _ = (d:ℝ)*((M:ℝ)-1)+∑ i ∈ I,(u i:ℝ)*((M:ℝ)-1) := by simp_rw [single]
    _ = _ := by rw [← sum_mul,← add_mul,hs]

theorem center_loose (I : Finset ι) (u : ι → ℕ) (d s M : ℕ)
    (hu : d+∑ i ∈ I,u i = s) (hd : d≤M) (hm : ∀ i ∈ I,u i≤M) :
    2*(pairs d+∑ i ∈ I,pairs (u i)) ≤ (s:ℝ)*((M:ℝ)-1) := by
  have h := slack_bound I u d s M hu hd hm
  have h₁ : 0 ≤ (d:ℝ)*((M:ℝ)-(d:ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hd))
  have h₂ : 0 ≤ ∑ i ∈ I,(u i:ℝ)*((M:ℝ)-(u i:ℝ)) :=
    sum_nonneg fun i hi => mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hm i hi))
  linarith only [h,h₁,h₂]

private theorem positive_slack (n : ℕ) (hn : 0<n) (hm : n<10) :
    (1:ℝ) ≤ (n:ℝ)*(10-(n:ℝ)) := by
  exact one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ n by omega))
    (by
      have h : (n:ℝ) ≤ 9 := by exact_mod_cast (show n ≤ 9 by omega)
      linarith only [h])

theorem center_nineteen (I : Finset ι) (u : ι → ℕ) (d : ℕ)
    (hu : d+∑ i ∈ I,u i = 19) (hd : d≤10) (hm : ∀ i ∈ I,u i≤10) :
    2*(pairs d+∑ i ∈ I,pairs (u i)) ≤ 170 := by
  classical
  have hx : (0<d ∧ d<10) ∨ ∃ i ∈ I, 0<u i ∧ u i<10 := by
    by_contra! h
    have H₁ : (10:ℕ) ∣ d := by
      have hh : d=0 ∨ d=10 := by omega
      rcases hh with rfl | rfl <;> simp
    have H₂ : (10:ℕ) ∣ ∑ i ∈ I,u i := by
      apply Finset.dvd_sum
      intro i hi
      have hh := h.2 i hi
      have h' := hm i hi
      have H : u i=0 ∨ u i=10 := by omega
      rcases H with H | H <;> simp [H]
    have H := Nat.dvd_add H₁ H₂
    rw [hu] at H
    exact (by decide : ¬ (10:ℕ) ∣ 19) H
  have h₁ : 0 ≤ (d:ℝ)*(10-(d:ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hd))
  have nn i (hi : i ∈ I) : 0 ≤ (u i:ℝ)*(10-(u i:ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hm i hi))
  have H := slack_bound I u d 19 10 hu hd hm
  push_cast at H
  rcases hx with ⟨hl,hh⟩ | ⟨i,hi,hl,hh⟩
  · have H₁ := positive_slack d hl hh
    have H₂ := sum_nonneg nn
    linarith only [H,H₁,H₂]
  · have H₁ := positive_slack (u i) hl hh
    have H₂ := single_le_sum (f := fun i => (u i:ℝ)*(10-(u i:ℝ))) nn hi
    linarith only [H,h₁,H₁,H₂]

def looseUpper (s : ℕ) := if s=19 then 170 else s*(cap s-1)

theorem small_endpoints : ∀ i : Fin 5, let s := 18+i.val
    endpointQ (1/(s:ℚ)) ((cap s:ℚ)/s) 4 < 859/500 ∧
    endpointQ (1/(s:ℚ)) ((cap s:ℚ)/s) (looseUpper s) < 859/500 := by decide +kernel

theorem small_endpoint_real (i : Fin 5) {H : ℝ} (h₄ : 4 ≤ H)
    (hH : H ≤ (looseUpper (18+i.val):ℝ)) :
    endpoint (1/((18+i.val:ℕ):ℝ)) ((cap (18+i.val):ℝ)/((18+i.val:ℕ):ℝ)) H < A := by
  let s := 18+i.val
  have hs : (18:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show 18 ≤ s by omega)
  have hc : ∀ i : Fin 5, cap (18+i.val) < 18+i.val := by decide +kernel
  have hc' : (cap s:ℝ) < (s:ℝ) := by exact_mod_cast hc i
  have hs₀ : (0:ℝ) < (s:ℝ) := by linarith
  have h₁ := (Rat.cast_lt (K:=ℝ)).2 (small_endpoints i).1
  have h₂ := (Rat.cast_lt (K:=ℝ)).2 (small_endpoints i).2
  rw [cast_endpoint] at h₁ h₂
  push_cast at h₁ h₂
  have he : (s:ℝ) = 18+(i.val:ℝ) := by dsimp [s]; push_cast; norm_num
  rw [← he] at h₁ h₂
  exact between (div_nonneg (by norm_num) hs₀.le) ((div_lt_one₀ hs₀).2 hc')
    (by norm_num) h₄ hH (by apply (div_lt_iff₀ hs₀).2; linarith) h₁ h₂

#print axioms center_nineteen
#print axioms small_endpoint_real
end XilonOverlap
