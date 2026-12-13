import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import SpecialProfiles

open scoped BigOperators
open Finset
namespace XILONAI.SpecialProfiles

/-- Weak duality for arbitrary finite covering, without an LP solver. -/
theorem finite_cover_certificate {R T : Type*} (cover : Finset R) (targets : Finset T)
    (covers : R → T → Prop) [DecidableRel covers] (w : T → ℝ)
    (hw : ∀ t ∈ targets, 0 ≤ w t)
    (hcover : ∀ t ∈ targets, ∃ r ∈ cover, covers r t)
    (capacity : ∀ r ∈ cover, (∑ t ∈ targets, if covers r t then w t else 0) ≤ 1) :
    (∑ t ∈ targets, w t) ≤ (cover.card : ℝ) := by
  calc
    (∑ t ∈ targets, w t) ≤ ∑ t ∈ targets, ∑ r ∈ cover, if covers r t then w t else 0 := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨r, hr, hrt⟩ := hcover t ht
      have hh := Finset.single_le_sum (f := fun a => if covers a t then w t else 0)
        (fun a (_ : a ∈ cover) => by
          split
          · exact hw t ht
          · exact le_rfl) hr
      simpa only [if_pos hrt] using hh
    _ = ∑ r ∈ cover, ∑ t ∈ targets, if covers r t then w t else 0 := Finset.sum_comm
    _ ≤ ∑ _r ∈ cover, (1:ℝ) := Finset.sum_le_sum capacity
    _ = (cover.card : ℝ) := by simp

/-- The non-saturating mixed loads in the two strict exclusions. -/
theorem ordinary_mixed_capacity (s : ℝ) (hs : 6 ≤ s) :
    2/s+1/(s-2)<1 ∧ 1/s+2/(s-2)<1 := by
  have ha : 0 < s := by linarith
  have hb : 0 < s-2 := by linarith
  have h1 : (1:ℝ)/s ≤ 1/6 := by
    exact one_div_le_one_div_of_le (by norm_num) hs
  have h2 : (1:ℝ)/(s-2) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor <;> linarith [show (2:ℝ)/s = 2*(1/s) by ring,
    show (2:ℝ)/(s-2) = 2*(1/(s-2)) by ring]

theorem pendent_mixed_capacity (s : ℝ) (hs : 4 ≤ s) :
    1/(s-1)+1/(s-2)<1 := by
  have h1 : (1:ℝ)/(s-1) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : (1:ℝ)/(s-2) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

inductive Special where
  | canonical | isolated | pendent | crossed | doubled | mirror
  deriving DecidableEq

noncomputable def margin (m : ℕ) : Special → ℝ
  | .canonical | .isolated | .pendent => 0
  | .crossed => (m:ℝ)^(m+1)/((m:ℝ)+2)
  | .doubled | .mirror => ((m:ℝ)+1)^m-2*(m:ℝ)^m

theorem margin_nonneg (m : ℕ) (hm : 2 ≤ m) (p : Special) :
    0 ≤ margin m p := by
  cases p <;> simp only [margin]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact (crossed_margin_pos m (by omega)).le
  · exact (doubled_margin_pos m hm).le
  · exact (doubled_margin_pos m hm).le

theorem margin_strict (m : ℕ) (hm : 2 ≤ m) (p : Special)
    (hp : p = .crossed ∨ p = .doubled ∨ p = .mirror) :
    0 < margin m p := by
  rcases hp with rfl | rfl | rfl
  · exact crossed_margin_pos m (by omega)
  · exact doubled_margin_pos m hm
  · exact doubled_margin_pos m hm

theorem special_cover_bound {R T : Type*} (cover : Finset R) (targets : Finset T)
    (covers : R → T → Prop) [DecidableRel covers] (w : T → ℝ)
    (m : ℕ) (hm : 2 ≤ m) (p : Special)
    (hw : ∀ t ∈ targets, 0 ≤ w t)
    (hcover : ∀ t ∈ targets, ∃ r ∈ cover, covers r t)
    (capacity : ∀ r ∈ cover, (∑ t ∈ targets, if covers r t then w t else 0) ≤ 1)
    (hmass : (∑ t ∈ targets, w t) = U m + margin m p) :
    U m ≤ (cover.card : ℝ) ∧
      (p = .crossed ∨ p = .doubled ∨ p = .mirror → U m < (cover.card : ℝ)) := by
  have H := finite_cover_certificate cover targets covers w hw hcover capacity
  rw [hmass] at H
  refine ⟨?_, fun hp => ?_⟩
  · linarith [margin_nonneg m hm p]
  · linarith [margin_strict m hm p hp]

#print axioms finite_cover_certificate
#print axioms ordinary_mixed_capacity
#print axioms pendent_mixed_capacity
#print axioms special_cover_bound
end XILONAI.SpecialProfiles
