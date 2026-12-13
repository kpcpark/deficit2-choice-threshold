import Greedy

namespace XilonGreedy.Run
open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] (R : Run ι)

def child (t : ℕ) (b : Bool) : ι := if b then R.left t else R.right t

theorem child_present (t : ℕ) (b : Bool) : R.child t b ∈ R.active (t+1) := by
  cases b
  · exact (R.children_at_next t).2
  · exact (R.children_at_next t).1

theorem child_half (t : ℕ) (b : Bool) : R.mass (R.child t b) = R.peak t/2 := by
  cases b
  · exact R.halfRight t
  · exact R.halfLeft t

/-- No label is used for a child if it has ever been present earlier. -/
def Fresh : Prop := ∀ t k, k ≤ t → ∀ b, R.child t b ∉ R.active k

theorem child_inj (hF : R.Fresh) {s t : ℕ} {a b : Bool}
    (h : R.child s a = R.child t b) : s=t ∧ a=b := by
  have hn : ¬ s<t := by
    intro hs
    apply hF t (s+1) (by omega) b
    rw [← h]
    exact R.child_present s a
  have hn' : ¬ t<s := by
    intro ht
    apply hF s (t+1) (by omega) a
    rw [h]
    exact R.child_present t b
  have he : s=t := by omega
  subst t
  refine ⟨rfl, ?_⟩
  cases a <;> cases b <;> simp only [child,Bool.false_eq_true,if_false,if_true] at h ⊢
  · exact (R.distinct s h.symm).elim
  · exact (R.distinct s h).elim

noncomputable def splitOf (i : ι) (start : ℕ) : ℕ := by
  classical
  exact if h : ∃ t ≥ start, R.pick t = i then Nat.find h else start

theorem splitOf_spec {i : ι} {start : ℕ} (hi : i ∈ R.active start)
    (hp : 0 < R.mass i) : start ≤ R.splitOf i start ∧ R.pick (R.splitOf i start) = i := by
  have he := R.eventually_selected hi hp
  unfold splitOf
  rw [dif_pos he]
  exact Nat.find_spec he

/-- Addresses are written from youngest edge to oldest. -/
noncomputable def time (root : ι) (start : ℕ) : List Bool → ℕ
  | [] => R.splitOf root start
  | b::p => R.splitOf (R.child (time root start p) b) (time root start p+1)

theorem time_mass {root : ι} {start : ℕ} (hi : root ∈ R.active start)
    (hp : 0 < R.mass root) (p : List Bool) :
    R.peak (R.time root start p) = R.mass root/(2:ℝ)^p.length := by
  induction p with
  | nil => simp [time,peak,(R.splitOf_spec hi hp).2]
  | cons b p ih =>
    let t := R.time root start p
    have hc : 0 < R.mass (R.child t b) := by
      rw [R.child_half]
      change 0 < R.peak (R.time root start p)/2
      rw [ih]
      positivity
    have hh := (R.splitOf_spec (R.child_present t b) hc).2
    change R.mass (R.pick (R.splitOf (R.child t b) (t+1))) = _
    rw [hh,R.child_half]
    change R.peak (R.time root start p)/2 = _
    rw [ih,List.length_cons,pow_succ]
    simp only [div_div]

theorem time_child {root : ι} {start : ℕ} (hi : root ∈ R.active start)
    (hp : 0 < R.mass root) (b : Bool) (p : List Bool) :
    R.time root start p < R.time root start (b::p) ∧
    R.pick (R.time root start (b::p)) = R.child (R.time root start p) b := by
  have hh : 0 < R.mass (R.child (R.time root start p) b) := by
    rw [R.child_half,R.time_mass hi hp]
    positivity
  exact R.splitOf_spec (R.child_present _ _) hh

theorem time_root_le {root : ι} {start : ℕ} (hi : root ∈ R.active start)
    (hp : 0 < R.mass root) : ∀ p, R.time root start [] ≤ R.time root start p := by
  intro p
  induction p with
  | nil => rfl
  | cons b p ih => exact ih.trans (R.time_child hi hp b p).1.le

theorem time_injective (hF : R.Fresh) {root : ι} {start : ℕ} (hi : root ∈ R.active start)
    (hp : 0 < R.mass root) : Function.Injective (R.time root start) := by
  intro p q
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp
    | cons b q =>
      exact fun he => False.elim ((ne_of_lt ((R.time_root_le hi hp q).trans_lt
        (R.time_child hi hp b q).1)) he)
  | cons a p ih =>
    cases q with
    | nil =>
      exact fun he => False.elim ((ne_of_lt ((R.time_root_le hi hp p).trans_lt
        (R.time_child hi hp a p).1)) he.symm)
    | cons b q =>
      intro he
      have hh := congrArg R.pick he
      rw [(R.time_child hi hp a p).2,(R.time_child hi hp b q).2] at hh
      obtain ⟨h₁,h₂⟩ := R.child_inj hF hh
      rw [h₂,ih h₁]

theorem time_from_start {root : ι} {start : ℕ} (hi : root ∈ R.active start)
    (hp : 0 < R.mass root) (p : List Bool) : start ≤ R.time root start p :=
  (R.splitOf_spec hi hp).1.trans (R.time_root_le hi hp p)

/-- Families rooted at different labels present in the same start state
    never charge the same step. -/
theorem time_disjoint (hF : R.Fresh) {x y : ι} {start : ℕ}
    (hx : x ∈ R.active start) (hy : y ∈ R.active start)
    (hxp : 0 < R.mass x) (hyp : 0 < R.mass y) (hne : x ≠ y) (p q : List Bool) :
    R.time x start p ≠ R.time y start q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil =>
      intro he
      have hh := congrArg R.pick he
      change R.pick (R.splitOf x start) = R.pick (R.splitOf y start) at hh
      rw [(R.splitOf_spec hx hxp).2,(R.splitOf_spec hy hyp).2] at hh
      exact hne hh
    | cons b q =>
      intro he
      have hh := congrArg R.pick he
      rw [(R.time_child hy hyp b q).2] at hh
      change R.pick (R.splitOf x start) = R.child (R.time y start q) b at hh
      rw [(R.splitOf_spec hx hxp).2] at hh
      exact hF _ _ (R.time_from_start hy hyp q) b (hh ▸ hx)
  | cons a p ih =>
    cases q with
    | nil =>
      intro he
      have hh := congrArg R.pick he
      rw [(R.time_child hx hxp a p).2] at hh
      change R.child (R.time x start p) a = R.pick (R.splitOf y start) at hh
      rw [(R.splitOf_spec hy hyp).2] at hh
      exact hF _ _ (R.time_from_start hx hxp p) a (hh.symm ▸ hy)
    | cons b q =>
      intro he
      have hh := congrArg R.pick he
      rw [(R.time_child hx hxp a p).2,(R.time_child hy hyp b q).2] at hh
      exact ih q (R.child_inj hF hh).1

#print axioms child_inj
#print axioms time_mass
#print axioms time_injective
#print axioms time_disjoint
end XilonGreedy.Run
