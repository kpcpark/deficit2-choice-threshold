import Transversals
import DualTransfer
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
variable {ι α : Type*} [DecidableEq α]

noncomputable def extensionMass (s : ℕ) (J : Finset (Finset α)) (R : Finset α) : ℝ := by
  classical
  exact ∑ T ∈ J, if R ⊆ T then (1/(s:ℝ))^(T.card-R.card) else 0

noncomputable def absoluteWeight (s : ℕ) (T : Finset α) : ℝ := (1/(s:ℝ))^T.card

private theorem eq_of_hits_subset (F : ι → Finset α) (R T : Finset α)
    (hR : Hits F R) (hT : MinHit F T) (hsub : R ⊆ T) : R = T := by
  by_contra hn
  exact ((minHit_iff_no_proper F T).mp hT).2 R (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩) hR

private theorem terminal_mass (s : ℕ) (R : Finset α) (J : Finset (Finset α))
    (h : ∀ T ∈ J, R ⊆ T → R = T) : extensionMass s J R ≤ 1 := by
  classical
  unfold extensionMass
  calc
    _ ≤ ∑ T ∈ ({R}:Finset (Finset α)), (if R ⊆ T then (1/(s:ℝ))^(T.card-R.card) else 0) := by
      rw [← sum_filter]
      have hsub : J.filter (fun T => R ⊆ T) ⊆ {R} := by
        intro T hT
        obtain ⟨ht,hh⟩ := mem_filter.mp hT
        exact mem_singleton.mpr (h T ht hh).symm
      simp only [sum_singleton,subset_rfl, if_true,Nat.sub_self,pow_zero]
      have H := sum_le_sum_of_subset_of_nonneg hsub
        (f := fun T => (1/(s:ℝ))^(T.card-R.card)) (fun _ _ _ => by positivity)
      simpa using H
    _ = _ := by simp

/-- Bounded-depth mass certificate. At a nonterminal partial transversal choose
an unhit list, sum the masses of the extensions by its colors, and divide
by s. Multiple choices for the same final hitting set only increase this sum. -/
theorem extension_bound_with_fuel (F : ι → Finset α) (s n : ℕ) (hs : 0<s)
    (hF : ∀ i, (F i).card ≤ s) (J : Finset (Finset α)) (R : Finset α)
    (hmin : ∀ T ∈ J, MinHit F T) (hfuel : ∀ T ∈ J, T.card ≤ R.card+n) :
    extensionMass s J R ≤ 1 := by
  classical
  induction n generalizing J R with
  | zero =>
    apply terminal_mass
    intro T ht hsub
    exact eq_of_subset_of_card_le hsub (by simpa using hfuel T ht)
  | succ n ih =>
    by_cases hhit : Hits F R
    · exact terminal_mass s R J (fun T ht hsub => eq_of_hits_subset F R T hhit (hmin T ht) hsub)
    · obtain ⟨i,hi⟩ : ∃ i, ¬ Meet R (F i) := by simpa only [Hits,not_forall] using hhit
      have hb (x : α) (hx : x ∈ F i) : x ∉ R := fun hr => hi ⟨x,hr,hx⟩
      have Hsub (x : α) (hx : x ∈ F i) :
          extensionMass s J (insert x R) ≤ 1 := by
        apply ih J (insert x R) hmin
        intro T ht
        rw [card_insert_of_notMem (hb x hx)]
        have H := hfuel T ht
        omega
      let f (x : α) (T : Finset α) : ℝ :=
        if insert x R ⊆ T then (1/(s:ℝ))^(T.card-(insert x R).card) else 0
      have Hpoint (T : Finset α) (ht : T ∈ J) :
          (if R ⊆ T then (1/(s:ℝ))^(T.card-R.card) else 0) ≤
          (1/(s:ℝ)) * ∑ x ∈ F i, f x T := by
        by_cases H : R⊆T
        · obtain ⟨x, hxt, hxi⟩ := (hmin T ht).1 i
          have hxs : insert x R ⊆ T := insert_subset hxt H
          have hle : (insert x R).card ≤ T.card := card_le_card hxs
          have hc : (insert x R).card = R.card+1 := card_insert_of_notMem (hb x hxi)
          have he : T.card-R.card = T.card-(insert x R).card+1 := by omega
          rw [if_pos H,he,pow_succ,mul_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have HH := single_le_sum (f := fun y => f y T) (s := F i)
            (fun y _ => by dsimp [f]; split <;> positivity) hxi
          simpa only [f,if_pos hxs] using HH
        · rw [if_neg H]
          apply mul_nonneg (by positivity)
          apply sum_nonneg
          intro y _
          dsimp [f]
          split <;> positivity
      have hS : (0:ℝ) < s := by exact_mod_cast hs
      calc
        extensionMass s J R ≤ ∑ T ∈ J, (1/(s:ℝ)) * ∑ x ∈ F i, f x T :=
          sum_le_sum (fun T hT => Hpoint T hT)
        _ = (1/(s:ℝ)) * ∑ x ∈ F i, extensionMass s J (insert x R) := by
          simp only [← mul_sum,extensionMass]
          rw [sum_comm]
        _ ≤ (1/(s:ℝ)) * ∑ _x ∈ F i, 1 :=
          mul_le_mul_of_nonneg_left (sum_le_sum Hsub) (by positivity)
        _ ≤ 1 := by
          simp only [sum_const,nsmul_eq_mul,mul_one,mul_comm (1/(s:ℝ)),mul_one_div]
          apply (div_le_iff₀ hS).2
          simpa using (show ((F i).card:ℝ) ≤ s by exact_mod_cast hF i)

theorem extension_bound (F : ι → Finset α) (s : ℕ) (hs : 0<s)
    (hF : ∀ i, (F i).card ≤ s) (J : Finset (Finset α)) (R : Finset α)
    (hmin : ∀ T ∈ J, MinHit F T) :
    extensionMass s J R ≤ 1 := by
  apply extension_bound_with_fuel F s (∑ T ∈ J,T.card) hs hF J R hmin
  intro T ht
  have H := single_le_sum (f := fun T : Finset α => T.card) (fun _ _ => Nat.zero_le _) ht
  omega

theorem finite_completion_bound (F : ι → Finset α) (s : ℕ) (hs : 0<s)
    (hF : ∀ i, (F i).card ≤ s)
    (J cover : Finset (Finset α)) (hmin : ∀ T ∈ J, MinHit F T)
    (hc : ∀ R ∈ cover, R.card=s) (hh : ∀ T ∈ J, ∃ R ∈ cover, R ⊆ T) :
    (∑ T ∈ J, absoluteWeight s T) * (s:ℝ)^s ≤ (cover.card:ℝ) := by
  classical
  let w (T : Finset α) := absoluteWeight s T * (s:ℝ)^s
  rw [Finset.sum_mul]
  apply XILONAI.SpecialProfiles.finite_cover_certificate cover J (fun R T => R ⊆ T) w
  · intro T ht
    dsimp [w,absoluteWeight]
    positivity
  · exact hh
  · intro R hR
    have H := extension_bound F s hs hF J R hmin
    have hs0 : (s:ℝ) ≠ 0 := by positivity
    convert H using 1
    apply Finset.sum_congr rfl
    intro T ht
    by_cases Hsub : R ⊆ T
    · have hcard := card_le_card Hsub
      have hpow : T.card = (T.card-R.card)+s := by have H := hc R hR; omega
      simp only [if_pos Hsub,w,absoluteWeight]
      conv_lhs => rw [hpow]
      rw [pow_add,div_pow,one_pow]
      field_simp [pow_ne_zero _ hs0]
      simp [hs0]
    · simp [Hsub]

variable [Fintype ι]

noncomputable def minimalUniverse (F : ι → Finset α) : Finset (Finset α) := by
  classical
  exact ((Finset.univ.biUnion F).powerset).filter (MinHit F)

theorem mem_minimalUniverse (F : ι → Finset α) (T : Finset α) :
    T ∈ minimalUniverse F ↔ MinHit F T := by
  classical
  simp only [minimalUniverse,mem_filter,mem_powerset]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := ((private_iff F T).mp h).2 x hx
  exact mem_biUnion.mpr ⟨i,mem_univ i,hi.1⟩

noncomputable def combinatorialWeight (s : ℕ) (F : ι → Finset α) : ℝ :=
  ∑ T ∈ minimalUniverse F, absoluteWeight s T

theorem weighted_completion (F : ι → Finset α) (s : ℕ) (hs : 0<s)
    (hF : ∀ i, (F i).card ≤ s)
    (cover : Finset (Finset α)) (hc : ∀ R ∈ cover, R.card=s)
    (hh : ∀ T, MinHit F T → ∃ R ∈ cover, R ⊆ T) :
    combinatorialWeight s F * (s:ℝ)^s ≤ (cover.card:ℝ) :=
  finite_completion_bound F s hs hF (minimalUniverse F) cover
    (fun T ht => (mem_minimalUniverse F T).mp ht) hc
    (fun T ht => hh T ((mem_minimalUniverse F T).mp ht))

#print axioms extension_bound
#print axioms weighted_completion
end XILONAI.WeightedExtension
