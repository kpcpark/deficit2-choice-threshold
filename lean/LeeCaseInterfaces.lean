import LeeTriangleGeometry
namespace XILONAI.LeeBridge
open Finset XILONAI.Transversals XILONAI.WeightedExtension
set_option autoImplicit false
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem type_S_from_lee_domain {r : ℕ} (F : Fin r → Finset α) (G : ι → Finset α)
    (s : ℕ) (hs : 8≤s) (hD : Disjoint (palette F) (palette G))
    (hf : ∀ i,(F i).card=s) (hg : ∀ i,(G i).card=s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j))
    (hdef : ∀ T : Finset α, Hits F T → r≤T.card+2)
    (hbound : ∀ x : Finset (Fin r) → ℝ, BipartiteChoice.InPr r x →
      (XILONAI.TSBridge.leeS:ℝ)≤BipartiteChoice.Psi (BipartiteChoice.suppS r) univ x)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Sum.elim F G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) :=
  type_S_cover_from_core F G hD s hs (fun i => (hf i).le) hG hg
    (core_weight_from_lee_domain F (by omega) hf hdef hbound) C hc hcover

def triangleFull (D : Fin 3 → Finset α) (A : Finset α) : Fin 4 → Finset α :=
  Fin.lastCases A D

theorem triangleFull_weight_eq (s : ℕ) (D : Fin 3 → Finset α) (A : Finset α) :
    combinatorialWeight s (triangleFull D A) =
      combinatorialWeight s (coreWithCenter D A) := by
  classical
  unfold combinatorialWeight
  congr 1
  ext T
  simp only [mem_minimalUniverse,MinHit]
  have hlast : triangleFull D A (Fin.last 3)=A := by rw [triangleFull,Fin.lastCases_last]
  have H (U : Finset α) : Hits (triangleFull D A) U ↔ Hits (coreWithCenter D A) U := by
    constructor
    · intro h
      rintro (i|u)
      · simpa [triangleFull,coreWithCenter] using h i.castSucc
      · simpa only [hlast,coreWithCenter,Sum.elim_inr] using h (Fin.last 3)
    · intro h i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [hlast,coreWithCenter,Sum.elim_inr] using h (.inr ())
      · simpa [triangleFull,coreWithCenter] using h (.inl j)
  simp_rw [H]

#print axioms type_S_from_lee_domain
#print axioms triangleFull_weight_eq
end XILONAI.LeeBridge
