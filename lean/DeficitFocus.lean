import DeficitLowCover
import FiniteTGraph
namespace XILONAI.DeficitFocus
open Finset BipartiteChoice XilonGrid XILONAI.DeficitOne XILONAI.WeightedExtension XILONAI.Transversals XILONAI.LeeBridge
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem minHit_congr_at {ι κ : Type*} (F : ι → Finset α) (G : κ → Finset α)
    (H : ∀ T,Hits F T ↔ Hits G T) (T : Finset α) :
    MinHit F T ↔ MinHit G T := by
  simp only [MinHit,H]

theorem hits_sum_at {ι κ : Type*} (F : ι → Finset α) (G : κ → Finset α) (T : Finset α) :
    Hits (Sum.elim F G) T ↔ Hits F T ∧ Hits G T := by
  exact ⟨fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩,
    fun h j => Sum.casesOn j h.1 h.2⟩

theorem hits_append_at {r k : ℕ} (F : Fin r → Finset α) (G : Fin k → Finset α) (T : Finset α) :
    Hits (Fin.append F G) T ↔ Hits F T ∧ Hits G T := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd k i),fun i => by simpa using h (Fin.natAdd r i)⟩
  · intro h i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa using h.1 j
    · intro j; simpa using h.2 j

theorem palette_sum_at {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → Finset α) (G : κ → Finset α) :
    palette (Sum.elim F G)=palette F∪palette G := by
  ext x
  simp only [mem_palette,mem_union]
  constructor
  · rintro ⟨i|j,h⟩
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr ⟨j,h⟩
  · rintro (⟨i,h⟩|⟨j,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,h⟩

theorem combine_disjoint {ι κ : Type} [Fintype ι] [Fintype κ] (F : ι → Finset α) (G : κ → Finset α)
    (hF : Pairwise fun i j => Disjoint (F i) (F j))
    (hG : Pairwise fun i j => Disjoint (G i) (G j))
    (hD : Disjoint (palette F) (palette G)) :
    Pairwise fun i j => Disjoint (Sum.elim F G i) (Sum.elim F G j) := by
  rintro (i|i) (j|j) h
  · exact hF (fun e => h (congrArg Sum.inl e))
  · exact hD.mono (fun x hx => (mem_palette F).2 ⟨i,hx⟩) (fun x hx => (mem_palette G).2 ⟨j,hx⟩)
  · exact hD.symm.mono (fun x hx => (mem_palette G).2 ⟨i,hx⟩) (fun x hx => (mem_palette F).2 ⟨j,hx⟩)
  · exact hG (fun e => h (congrArg Sum.inr e))

theorem focus_on_connected (s : ℕ) (hs : 6≤s)
    (base : ∀ {r : ℕ} {κ : Type} [Fintype κ] (A : Fin r → Finset α) (G : κ → Finset α),
      r+Fintype.card κ=s+2 → 1≤r → IsUniform s A → (intersectionGraph A).Connected →
      deficit A=2 → (∀ i,(G i).card=s) → (Pairwise fun i j => Disjoint (G i) (G j)) →
      Disjoint (palette A) (palette G) → ∀ C : Finset (Finset α),
      (∀ R∈C,R.card=s) → (∀ T,MinHit (Sum.elim A G) T → ∃ R∈C,R⊆T) →
      (XILONAI.Energy.canonical s:ℝ)≤(C.card:ℝ)) :
    ∀ {r : ℕ} {κ : Type} [Fintype κ] (A : Fin r → Finset α) (G : κ → Finset α),
      r+Fintype.card κ=s+2 → 1≤r → IsUniform s A → deficit A≤2 →
      (∀ i,(G i).card=s) → (Pairwise fun i j => Disjoint (G i) (G j)) →
      Disjoint (palette A) (palette G) → ∀ C : Finset (Finset α),
      (∀ R∈C,R.card=s) → (∀ T,MinHit (Sum.elim A G) T → ∃ R∈C,R⊆T) →
      (XILONAI.Energy.canonical s:ℝ)≤(C.card:ℝ) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro κ _ A G hsize hr hu hd hg hG hsep C hc hh
    classical
    have Hcover := weighted_completion (Sum.elim A G) s (by omega)
      (by rintro (i|i); exact (hu i).le; exact (hg i).le) C hc hh
    have CoverA : hittingWeight s A*(s:ℝ)^s≤(C.card:ℝ) := by
      rwa [weight_isolated_extension A G hsep s (by omega) hG hg,weight_eq_lee] at Hcover
    by_cases hlow : deficit A≤1
    · have hW := deficit_le_one_weight_ge_p (by omega) hr A hu hlow
      exact (XILONAI.TSBridge.cover_strict_from_weight s _ _ _ (by omega) hW (low_deficit_strict s hs) CoverA).le
    have hd2 : deficit A=2 := by omega
    by_cases conn : (intersectionGraph A).Connected
    · exact base A G hsize hr hu conn hd2 hg hG hsep C hc hh
    obtain ⟨r₁,r₂,e,F₁,F₂,hr₁,hr₂,he,hf,hdis⟩ := split_disconnected hr A conn
    have EQ : A ∘ e = Fin.append F₁ F₂ := funext hf
    have E₁ (i : Fin r₁) : A (e (Fin.castAdd r₂ i))=F₁ i := by
      simpa using hf (Fin.castAdd r₂ i)
    have E₂ (i : Fin r₂) : A (e (Fin.natAdd r₁ i))=F₂ i := by
      simpa using hf (Fin.natAdd r₁ i)
    have U₁ : IsUniform s F₁ := fun i => (congrArg Finset.card (E₁ i)).symm.trans (hu _)
    have U₂ : IsUniform s F₂ := fun i => (congrArg Finset.card (E₂ i)).symm.trans (hu _)
    have sub₁ : palette F₁ ⊆ palette A := by
      intro x hx
      obtain ⟨i,hi⟩ := (mem_palette F₁).1 hx
      exact (mem_palette A).2 ⟨e (Fin.castAdd r₂ i),(E₁ i).symm ▸ hi⟩
    have sub₂ : palette F₂ ⊆ palette A := by
      intro x hx
      obtain ⟨i,hi⟩ := (mem_palette F₂).1 hx
      exact (mem_palette A).2 ⟨e (Fin.natAdd r₁ i),(E₂ i).symm ▸ hi⟩
    have dsum : deficit A=deficit F₁+deficit F₂ := by
      rw [←deficit_comp_equiv e A,EQ]
      exact deficit_append F₁ F₂ (isUniform_allNonempty (by omega) U₁) (isUniform_allNonempty (by omega) U₂) hdis
    have Hhit (T : Finset α) : Hits A T ↔ Hits F₁ T ∧ Hits F₂ T := by
      rw [←hits_append_at]
      constructor
      · intro H i
        rw [←hf i]
        exact H (e i)
      · intro H i
        have K := H (e.symm i)
        rwa [←hf,Equiv.apply_symm_apply] at K
    have sep₁ := hsep.mono_left sub₁
    have sep₂ := hsep.mono_left sub₂
    by_cases z₁ : deficit F₁=0
    · let H := Sum.elim F₁ G
      have HU : ∀ i,(H i).card=s := by rintro (i|i); exact U₁ i; exact hg i
      have Hpair := combine_disjoint F₁ G (no_matching_one_of_deficit_zero
        (isUniform_allNonempty (by omega) U₁) z₁) hG sep₁
      have Hsep : Disjoint (palette F₂) (palette H) := by
        rw [palette_sum_at]
        exact disjoint_union_right.mpr ⟨hdis.symm,sep₂⟩
      have Hit (T : Finset α) : Hits (Sum.elim F₂ H) T ↔ Hits (Sum.elim A G) T := by
        rw [hits_sum_at,hits_sum_at,hits_sum_at,Hhit]
        tauto
      exact ih r₂ (by omega) F₂ H (by simp; omega) hr₂ U₂ (by omega) HU Hpair Hsep C hc
        (fun T h => hh T ((minHit_congr_at _ _ Hit T).1 h))
    by_cases z₂ : deficit F₂=0
    · let H := Sum.elim F₂ G
      have HU : ∀ i,(H i).card=s := by rintro (i|i); exact U₂ i; exact hg i
      have Hpair := combine_disjoint F₂ G (no_matching_one_of_deficit_zero
        (isUniform_allNonempty (by omega) U₂) z₂) hG sep₂
      have Hsep : Disjoint (palette F₁) (palette H) := by
        rw [palette_sum_at]
        exact disjoint_union_right.mpr ⟨hdis,sep₁⟩
      have Hit (T : Finset α) : Hits (Sum.elim F₁ H) T ↔ Hits (Sum.elim A G) T := by
        rw [hits_sum_at,hits_sum_at,hits_sum_at,Hhit]
        tauto
      exact ih r₁ (by omega) F₁ H (by simp; omega) hr₁ U₁ (by omega) HU Hpair Hsep C hc
        (fun T h => hh T ((minHit_congr_at _ _ Hit T).1 h))
    have L := split_deficit_one_weight F₁ F₂ hs (by omega) hr₁ hr₂ U₁ U₂ (by omega) (by omega)
    rw [←hittingWeight_append s F₁ F₂ hdis,←EQ,hittingWeight_comp_equiv] at L
    exact (XILONAI.TSBridge.cover_strict_from_weight s _ _ _ (by omega) le_rfl L CoverA).le

#print axioms focus_on_connected
end XILONAI.DeficitFocus
