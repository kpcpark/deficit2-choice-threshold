import FiniteSCoordinates
import FiniteSScale
import BipartiteChoice.TypeSBridge
namespace XILONAI.FiniteS
open Finset BipartiteChoice XILONAI.FiniteT XILONAI.LeeBridge XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem integer_domain_bound (s : ℕ) (hs : 5≤s) (check : thresholdCheck s=true)
    (mass : Finset (Fin 5) → ℝ) (hx : InPr 5 mass)
    (u : ℕ → ℕ) (hu : ∀ k∈allowed, mass (decode5 k)=((u k:ℕ):ℝ)/s) :
    (XILONAI.Energy.canonical s:ℝ) < Psi (suppS 5) univ mass*(s:ℝ)^s := by
  have hrows (i : Fin 5) : u (2^i.val) + ((nonsingles.filter (fun k => k.testBit i.val)).map u).sum=s := by
    let keys := (2^i.val)::nonsingles.filter (fun k => k.testBit i.val)
    have H : ∀ i : Fin 5,
       (((2^i.val)::nonsingles.filter (fun k => k.testBit i.val)).map decode5).toFinset =
         (suppS 5).filter (fun Q => i∈Q) := by decide +kernel
    have N : ∀ i : Fin 5, (((2^i.val)::nonsingles.filter (fun k => k.testBit i.val)).map decode5).Nodup := by decide +kernel
    have A : ∀ i : Fin 5, ∀ k∈(2^i.val)::nonsingles.filter (fun k => k.testBit i.val),k∈allowed := by
      decide +kernel
    have R := hx.2.1 i
    rw [←H i,List.sum_toFinset _ (N i),List.map_map] at R
    change (keys.map (fun k => mass (decode5 k))).sum=1 at R
    rw [List.map_congr_left (fun k hk => hu k (A i k hk))] at R
    have Hsum (l : List ℕ) : (l.map (fun k => (u k:ℝ)/s)).sum = ((l.map u).sum:ℝ)/s := by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]
    rw [Hsum,div_eq_iff (by positivity : (s:ℝ)≠0),one_mul] at R
    exact_mod_cast R
  have HN : nonsingles.Nodup := by decide +kernel
  have HK : ∀ k∈nonsingles,k<32 ∧ k∉singles := by decide +kernel
  have HB : ∀ k∈nonsingles, ∃ i : Fin 5,k.testBit i.val=true := by decide +kernel
  have HA : ∀ k∈allowed,k∈singles ∨ k∈nonsingles := by decide +kernel
  have NAM : ∀ k∈nonsingles,k∈allowed := by decide +kernel
  have HD : ∀ k∈nonsingles,decode5 k∈suppS 5 := by decide +kernel
  have OK : ∀ a∈nonsingles,∀ b∈nonsingles,u a≠0 → u b≠0 → a|||b≠31 := by
    intro a ha b hb pa pb hab
    let P : Finset (Finset (Fin 5)) := {decode5 a,decode5 b}
    have hp : ∀ Q∈P,Q∈suppS 5 ∧ 0<mass Q := by
      intro Q hQ
      simp only [P,mem_insert,mem_singleton] at hQ
      rcases hQ with rfl|rfl
      · exact ⟨HD a ha,by rw [hu a (NAM a ha)]; exact div_pos (by exact_mod_cast (Nat.pos_of_ne_zero pa)) (by positivity)⟩
      · exact ⟨HD b hb,by rw [hu b (NAM b hb)]; exact div_pos (by exact_mod_cast (Nat.pos_of_ne_zero pb)) (by positivity)⟩
    have hc : Covers P univ := by
      intro i _
      have T : (a|||b).testBit i.val=true := by
        rw [hab]
        exact (show ∀ j : Fin 5,(31:ℕ).testBit j.val = true by decide) i
      rw [Nat.testBit_or,Bool.or_eq_true] at T
      rcases T with h|h
      · exact mem_biUnion.mpr ⟨decode5 a,by simp [P],mem_filter.mpr ⟨mem_univ _,h⟩⟩
      · exact mem_biUnion.mpr ⟨decode5 b,by simp [P],mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have huge := hx.2.2 P hp hc
    have tiny : P.card≤2 := card_le_two
    omega
  let left := Array.replicate 5 s
  let z0 := Array.replicate 32 0
  let z := replay u nonsingles left z0
  have cap (i : Fin 5) : ((nonsingles.filter (fun k => k.testBit i.val)).map u).sum ≤ left[i.val]?.getD 0 := by
    have h := hrows i
    simp [left,Array.getElem?_replicate,i.isLt]
    omega
  have rows (i : Fin 5) : left[i.val]?.getD 0 =
      u (2^i.val) + ((nonsingles.filter (fun k => k.testBit i.val)).map u).sum := by
    simp [left,Array.getElem?_replicate,i.isLt,hrows i]
  have tr : Trace nonsingles left z0 0 z :=
    replay_trace u nonsingles left z0 0 HB OK (by simp) cap (by simp [left])
  have rc : ∀ j∈allowed,z[j]?.getD 0=u j := by
    intro j hj
    have e := replay_lookup u nonsingles left z0 (by simp [left]) (by simp [z0])
      HN HK rows (by intro k hk; simp [z0,(HK k hk).1]) j
    exact e.trans (if_pos (HA j hj))
  have EV := finite_S_scale s hs z mass hx (by
    intro t ht k hk
    have hav := (pick_subset 5 allowed t (List.mem_filter.mp ht).1).subset hk
    rw [rc k hav,hu k hav])
  rw [EV]
  exact_mod_cast scan_score_sound s check z tr

theorem finite_S_small_core {r : ℕ} (s : ℕ) (hs : 5≤s) (h1 : 1≤r) (h5 : r≤5)
    (check : thresholdCheck s=true) (F : Fin r → Finset α)
    (hU : ∀ i,(F i).card=s) (hdef : ∀ T,Hits F T → r≤T.card+2) :
    (XILONAI.Energy.canonical s:ℝ) < combinatorialWeight s F*(s:ℝ)^s := by
  classical
  let x := supportMass s F
  have hx : InPr r x := inPr_of_uniform_core F (by omega) hU hdef
  let y := pad5 h5 x
  have hy : InPr 5 y := pad5_valid h1 h5 hx
  let u := fun k : ℕ =>
    let S := decode5 k
    if ∀ v∈S,v.val<r then
      (supportClass F (univ.filter fun i : Fin r => Fin.castLE h5 i∈S)).card
    else if ∃ j : Fin 5,r≤j.val ∧ S={j} then s else 0
  have H := integer_domain_bound s hs check y hy u (by
    intro k hk
    simp only [u,y,pad5]
    split <;> try rfl
    split <;> simp [show (s:ℝ)≠0 by positivity])
  change (XILONAI.Energy.canonical s:ℝ) < Psi (suppS 5) univ (pad5 h5 x)*(s:ℝ)^s at H
  rw [pad5_preserves_weight h5 x,lee_psi_eq_weight F (suppS r)
    (support_positive_sub_suppS F (by omega : 0<s) hU hdef)] at H
  exact H

#print axioms finite_S_small_core
end XILONAI.FiniteS
