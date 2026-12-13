import DeficitFocus
namespace XILONAI.DeficitFocus
open Finset BipartiteChoice XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem midpoint_pow (m : ℝ) (hm : 0≤m) (n : ℕ) :
    2*(m+1)^n ≤ (m+2)^n + m^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have H := mul_le_mul_of_nonneg_right ih (show 0≤m+1 by linarith)
    have K := pow_le_pow_left₀ hm (show m≤m+2 by linarith) n
    simp only [pow_succ]
    nlinarith only [H,K]

theorem canonical_eq_U (m : ℕ) :
    (XILONAI.Energy.canonical (m+2):ℝ)=XILONAI.SpecialProfiles.U m := by
  have H := midpoint_pow (m:ℝ) (by positivity) (m+2)
  have h : 2*(m+1)^(m+2) ≤ (m+2)^(m+2)+m^(m+2)+(m+2)*m^m :=
    (by exact_mod_cast H : 2*(m+1)^(m+2)≤(m+2)^(m+2)+m^(m+2)).trans (Nat.le_add_right ..)
  unfold XILONAI.Energy.canonical XILONAI.SpecialProfiles.U
  let n := m+2
  have e1 : m+2-1=m+1 := by omega
  have e2 : m+2-2=m := by omega
  rw [e1,e2,Nat.cast_sub h]
  push_cast
  ring

theorem type_C_from_graph {r s : ℕ} {κ : Type} [Fintype κ] (F : Fin r → Finset α)
    (G : κ → Finset α) (hs : 6≤s) (hr : 2≤r) (hn : r+Fintype.card κ=s+2)
    (hf : IsUniform s F) (hg : ∀ i,(G i).card=s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j))
    (hD : Disjoint (palette F) (palette G))
    (hC : HasVertexCoverLeTwo (intersectionGraph F))
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Sum.elim F G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)≤(C.card:ℝ) := by
  classical
  obtain ⟨a,b,cov⟩ := hC
  let b' : Fin r := if a=b then (if a.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩) else b
  have hab : a≠b' := by
    intro h
    have H := congrArg Fin.val h
    by_cases h₁ : a=b
    · by_cases h₂ : a.val=0
      · have E : b'=(⟨1,by omega⟩ : Fin r) := by dsimp only [b']; rw [if_pos h₁,if_pos h₂]
        rw [E,h₂] at H
        change (0:ℕ)=1 at H
        exact Nat.zero_ne_one H
      · have E : b'=(⟨0,by omega⟩ : Fin r) := by dsimp only [b']; rw [if_pos h₁,if_neg h₂]
        rw [E] at H
        exact h₂ H
    · exact h₁ (by simpa [b',h₁] using h)
  have cv (i j : Fin r) (h : (intersectionGraph F).Adj i j) :
      i=a ∨ i=b' ∨ j=a ∨ j=b' := by
    by_cases h₁ : a=b
    · have h := cov i j h
      rw [←h₁] at h
      tauto
    · simpa [b',h₁] using cov i j h
  let L : Finset (Fin r) := (univ.erase a).erase b'
  have memL (i : Fin r) : i∈L ↔ i≠a ∧ i≠b' := by simp [L,and_comm]
  have Lcard : L.card=r-2 := by
    unfold L
    rw [card_erase_of_mem (by simp [hab.symm]),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  let B : L ⊕ κ → Finset α := Sum.elim (fun i : L => F i.val) G
  have bd : Pairwise fun i j => Disjoint (B i) (B j) := by
    change Pairwise (fun i j => Disjoint (Sum.elim (fun i : L => F i.val) G i) (Sum.elim (fun i : L => F i.val) G j))
    refine combine_disjoint (fun i : L => F i.val) G ?_ hG ?_
    · intro i j h
      by_contra x
      have ne : i.val≠j.val := fun e => h (Subtype.ext e)
      rcases cv i.val j.val ⟨ne,not_disjoint_iff_nonempty_inter.mp x⟩ with e|e|e|e
      · exact ((memL _).mp i.property).1 e
      · exact ((memL _).mp i.property).2 e
      · exact ((memL _).mp j.property).1 e
      · exact ((memL _).mp j.property).2 e
    · apply hD.mono_left
      intro x hx
      obtain ⟨i,hi⟩ := (mem_palette _).1 hx
      exact (mem_palette F).2 ⟨i.val,hi⟩
  have Bu : ∀ i,(B i).card=s := by rintro (i|i); exact hf i.val; exact hg i
  have Hsize : Fintype.card (L ⊕ κ)=s := by simp [Lcard]; omega
  have hh (T : Finset α) : Hits (Lists B (F a) (F b')) T ↔ Hits (Sum.elim F G) T := by
    constructor
    · intro H j
      rcases j with i|i
      · by_cases h₁ : i=a
        · subst i; exact H (.inr false)
        by_cases h₂ : i=b'
        · subst i; exact H (.inr true)
        exact H (.inl (.inl ⟨i,(memL _).mpr ⟨h₁,h₂⟩⟩))
      · exact H (.inl (.inr i))
    · intro H j
      rcases j with (i|i)|b
      · exact H (.inl i.val)
      · exact H (.inr i)
      · cases b with
        | false => exact H (.inl a)
        | true => exact H (.inl b')
  let m := s-2
  have em : m+2=s := by dsimp [m]; omega
  have P :=
    XILONAI.FiniteTypeC.type_C_pair_range B (F a) (F b') m (by omega) (by rwa [em])
      bd (by rwa [em]) (by rw [em,hf a]) (by rw [em,hf b']) C (by rwa [Hsize])
      (fun T h => hcover T ((minHit_congr_at _ _ hh T).1 h))
  rw [←canonical_eq_U,em] at P
  exact P

#print axioms type_C_from_graph
end XILONAI.DeficitFocus
