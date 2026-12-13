import DisjointCore
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

theorem minimal_universe_disjoint (G : κ → Finset α)
    (hG : Pairwise fun i j => Disjoint (G i) (G j)) :
    minimalUniverse G=choiceSets G := by
  classical
  ext T
  rw [mem_minimalUniverse,mem_choiceSets_iff G hG,private_iff]
  constructor
  · rintro ⟨hit,priv⟩
    constructor
    · intro i
      obtain ⟨x,hx,hxi⟩ := hit i
      obtain ⟨j,hj⟩ := priv x hx
      have e : j=i := by
        by_contra hn
        exact disjoint_left.mp (hG hn) hj.1 hxi
      exact ⟨x,hx,e ▸ hj⟩
    · intro x hx
      obtain ⟨i,hi⟩ := priv x hx
      exact ⟨i,hi.1⟩
  · rintro ⟨priv,inside⟩
    constructor
    · intro i
      obtain ⟨x,hx,hi⟩ := priv i
      exact ⟨x,hx,hi.1⟩
    · intro x hx
      obtain ⟨i,hxi⟩ := inside x hx
      obtain ⟨y,hy,hi⟩ := priv i
      exact ⟨i,(hi.2 x hx hxi).symm ▸ hi⟩

theorem isolated_weight_one (G : κ → Finset α) (s : ℕ) (hs : 0<s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j)) (sz : ∀ i,(G i).card=s) :
    combinatorialWeight s G=1 := by
  classical
  unfold combinatorialWeight
  rw [minimal_universe_disjoint G hG]
  calc
    _ = ∑ T ∈ choiceSets G, (1/(s:ℝ))^Fintype.card κ := by
      apply sum_congr rfl
      intro T hT
      rw [absoluteWeight,card_choiceSet G hG T hT]
    _ = 1 := by
      simp only [sum_const,nsmul_eq_mul,card_choiceSets G hG,sz,prod_const,card_univ,Nat.cast_pow,
        one_div,inv_pow]
      exact mul_inv_cancel₀ (by positivity)

theorem weight_isolated_extension (F : ι → Finset α) (G : κ → Finset α)
    (hD : Disjoint (palette F) (palette G)) (s : ℕ) (hs : 0<s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j)) (sz : ∀ i,(G i).card=s) :
    combinatorialWeight s (Sum.elim F G)=combinatorialWeight s F := by
  rw [weight_disjoint_product F G hD,isolated_weight_one G s hs hG sz,mul_one]

/-- Type S core lower bound transfers to the whole covering problem.
The geometric core bound is explicitly supplied by the caller. -/
theorem type_S_cover_from_core (F : ι → Finset α) (G : κ → Finset α)
    (hD : Disjoint (palette F) (palette G)) (s : ℕ) (hs : 8≤s)
    (hF : ∀ i,(F i).card≤s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j)) (sz : ∀ i,(G i).card=s)
    (hCore : (XILONAI.TSBridge.leeS:ℝ)≤combinatorialWeight s F)
    (cover : Finset (Finset α)) (hc : ∀ R∈cover,R.card=s)
    (hh : ∀ T,MinHit (Sum.elim F G) T → ∃ R∈cover,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(cover.card:ℝ) := by
  have H := weighted_completion (Sum.elim F G) s (by omega)
    (by rintro (i|i); exact hF i; exact (sz i).le) cover hc hh
  rw [weight_isolated_extension F G hD s (by omega) hG sz] at H
  exact XILONAI.TSBridge.cover_strict_from_weight s _ _ _ (by omega)
    hCore (XILONAI.TSBridge.strict_S_comparison s hs) H

#print axioms weight_isolated_extension
#print axioms type_S_cover_from_core
end XILONAI.WeightedExtension
