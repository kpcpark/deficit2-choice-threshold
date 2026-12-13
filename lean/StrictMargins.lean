import UniformDual

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem strict_profile_bound (B : ι → Finset α) (A D : Finset α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hs : 4 ≤ m) (hn : Fintype.card ι = m+2)
    (hB : ∀ j, (B j).card ≤ m+2)
    (hr : ∀ j, (neutralBlocks B A D j).card ≤ m+1)
    (ha : ∀ j, (B j ∩ A).card ≤ 2) (hd : ∀ j, (B j ∩ D).card ≤ 2)
    (e : (exteriorPalette B A = ∅ ∧ exteriorPalette B D = ∅) ∨
      ∃ a d, exteriorPalette B A = {a} ∧ exteriorPalette B D = {d})
    (margin : ℝ) (hm : 0 < margin)
    (mass : (∑ T ∈ targetUniverse B A D,
      uniformWeight B A D ((m:ℝ)+2) ((m:ℝ)+1) (((m:ℝ)+1)^2) T) =
      XILONAI.SpecialProfiles.U m + margin)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T) :
    XILONAI.SpecialProfiles.U m + margin ≤ (cover.card:ℝ) ∧
      XILONAI.SpecialProfiles.U m < (cover.card:ℝ) := by
  have hp : Fintype.card ι-2 ≤ m+1 := by omega
  have hM : Fintype.card ι-2 ≤ (m+1)^2 := by
    have hh := Nat.mul_le_mul_left (m+1) (show 1 ≤ m+1 by omega)
    rw [pow_two]
    simp only [Nat.mul_one] at hh
    exact hp.trans hh
  have hpair (j k : ι) (_ : j ≠ k) :
      (neutralBlocks B A D j).card * (neutralBlocks B A D k).card ≤ (m+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (hr j) (hr k)
  have hgap (j : ι) :
      (neutralBlocks B A D j).card * (Fintype.card ι-2) ≤ (m+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (hr j) hp
  have hh := uniform_cover_lower B A D (m+1) ((m+1)^2) bd hAD (by omega) hp hM
    (fun j => hn.symm ▸ hB j) hr hpair hgap ha hd e cover hcard hcover
  have hx : XILONAI.SpecialProfiles.U m + margin ≤ (cover.card:ℝ) := by
    simpa only [hn,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,mass] using hh
  exact ⟨hx,by linarith⟩

theorem crossed_mass_from_counts (B : ι → Finset α) (A D : Finset α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D) :
    let s : ℝ := m+2
    let p : ℝ := m+1
    let q : ℝ := m
    (((bothChoices B A D).card:ℝ) = s^(m+2)-2*s*p^(m+1)+p^2*q^m) →
    ((((oneATargets B A D).card:ℝ)+((oneATargets B D A).card:ℝ)) =
      2*(s*p^(m+1)-p^2*q^m)) →
    (((twoExternal B A D).card:ℝ) = p^2*q^m) →
    (((allDoubled B A D).card:ℝ) = p^2*q^m) →
    (∑ T ∈ targetUniverse B A D,uniformWeight B A D s p (p^2) T) =
      XILONAI.SpecialProfiles.U m + q^(m+1)/s := by
  dsimp only
  intro hF hOne hTwo hDb
  rw [uniform_total_counts B A D _ _ _ bd hAD,hF,hOne,hTwo,hDb,
      ← XILONAI.SpecialProfiles.crossed_mass m]
  have hp : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp [hp]
  <;> ring

theorem doubled_mass_from_counts (B : ι → Finset α) (A D : Finset α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D) :
    let s : ℝ := m+2
    let p : ℝ := m+1
    let q : ℝ := m
    (((bothChoices B A D).card:ℝ) = s^(m+2)-s*q*p^m-p^(m+2)+p*(q-1)*q^m) →
    (oneATargets B A D = ∅) → (oneATargets B D A = ∅) →
    (twoExternal B A D = ∅) →
    (((allDoubled B A D).card:ℝ) = p^2*q^m) →
    (∑ T ∈ targetUniverse B A D,uniformWeight B A D s p (p^2) T) =
      XILONAI.SpecialProfiles.U m + (p^m - 2*q^m) := by
  dsimp only
  intro hF hA hD hTwo hDb
  rw [uniform_total_counts B A D _ _ _ bd hAD,hF,hA,hD,hTwo,hDb,
      ← XILONAI.SpecialProfiles.doubled_mass m]
  simp only [card_empty,Nat.cast_zero,zero_add,zero_div,add_zero]
  have hp : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp [hp]
  <;> ring

#print axioms strict_profile_bound
#print axioms crossed_mass_from_counts
#print axioms doubled_mass_from_counts
end XILONAI.Transversals
