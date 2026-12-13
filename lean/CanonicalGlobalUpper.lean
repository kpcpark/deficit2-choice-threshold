import CanonicalGraphC
import CanonicalOptimal
namespace XILONAI.DeficitFocus
open Finset BipartiteChoice XILONAI.WeightedExtension XILONAI.Transversals XILONAI.LeeBridge
set_option autoImplicit false

def row {s : ℕ} (i : Fin s) : Finset (Fin s × Fin s) :=
  univ.map ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
def col {s : ℕ} (j : Fin s) : Finset (Fin s × Fin s) :=
  univ.map ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem mem_row {s : ℕ} (i : Fin s) (p : Fin s × Fin s) :
    p∈row i ↔ p.1=i := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    rfl
  · intro h
    exact mem_map.mpr ⟨p.2,mem_univ _,Prod.ext h.symm rfl⟩

@[simp] theorem mem_col {s : ℕ} (i : Fin s) (p : Fin s × Fin s) :
    p∈col i ↔ p.2=i := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    rfl
  · intro h
    exact mem_map.mpr ⟨p.1,mem_univ _,Prod.ext rfl h.symm⟩

theorem canonical_global_upper (s : ℕ) (hs : 6≤s) :
    ∃ (F : Fin (s+2) → Finset (Fin s × Fin s)) (C : Finset (Finset (Fin s × Fin s))),
      IsUniform s F ∧ s≤tau F ∧ C.card=XILONAI.Energy.canonical s ∧
      (∀ R∈C,R.card=s) ∧ (∀ T,MinHit F T → ∃ R∈C,R⊆T) := by
  classical
  let z : Fin s := ⟨0,by omega⟩
  let o : Fin s := ⟨1,by omega⟩
  have zo : z≠o := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let A := col z
  let D := col o
  let B : Fin s → Finset (Fin s × Fin s) := row
  let a := fun i : Fin s => (i,z)
  let d := fun i : Fin s => (i,o)
  let f := fun i : Fin s => if i=z then o else z
  have hf i : f i≠i := by
    by_cases h : i=z
    · simp [f,h,zo.symm]
    · simpa only [f,if_neg h] using (Ne.symm h)
  have bd : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j h
    apply disjoint_left.mpr
    intro p hp hq
    have H := (mem_row i p).1 hp
    have K := (mem_row j p).1 hq
    exact h (H.symm.trans K)
  have hAD : Disjoint A D := by
    apply disjoint_left.mpr
    intro p hp hq
    exact zo (((mem_col z p).1 hp).symm.trans ((mem_col o p).1 hq))
  have as (i : Fin s) : B i∩A={a i} := by
    ext p
    simp [B,A,a,Prod.ext_iff]
  have ds (i : Fin s) : B i∩D={d i} := by
    ext p
    simp [B,D,d,Prod.ext_iff]
  have bs (i : Fin s) : (B i).card=s := by simp [B,row]
  have ac : A.card=s := by simp [A,col]
  have dc : D.card=s := by simp [D,col]
  have eo (E : Finset (Fin s × Fin s)) : exteriorPalette B E=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    exact ((mem_exteriorPalette B E x).mp h).2 x.1 ((mem_row _ _).mpr rfl)
  let m := s-2
  have em : m+2=s := by dsimp [m]; omega
  have aS (i : Fin s) : (B i \ A).card=m+1 := by
    have h := card_sdiff_add_card_inter (B i) A
    rw [as,card_singleton,bs] at h
    omega
  have dS (i : Fin s) : (B i \ D).card=m+1 := by
    have h := card_sdiff_add_card_inter (B i) D
    rw [ds,card_singleton,bs] at h
    omega
  have rS (i : Fin s) : (neutralBlocks B A D i).card=m := by
    unfold neutralBlocks
    have R : B i∩(A∪D) = {a i,d i} := by rw [inter_union_distrib_left,as,ds]; rfl
    have D' : a i≠d i := fun e => zo (congrArg Prod.snd e)
    have h := card_sdiff_add_card_inter (B i) (A∪D)
    rw [R,card_pair D',bs] at h
    omega
  let C := canonicalRights B A D a d f
  obtain ⟨cardC,sizeC,coverC⟩ :=
    canonical_optimal B A D a d f m bd hAD as ds (eo A) (eo D) hf (by omega)
      (by rw [Fintype.card_fin,em]) (by simpa only [em] using bs) aS dS rS
  have hIndex : Fintype.card (Fin s ⊕ Bool)=s+2 := by simp
  let e : (Fin s ⊕ Bool) ≃ Fin (s+2) := Fintype.equivFinOfCardEq hIndex
  let F : Fin (s+2) → Finset (Fin s × Fin s) := (Lists B A D) ∘ e.symm
  have hU : IsUniform s F := by
    intro i
    change (Lists B A D (e.symm i)).card=s
    rcases (e.symm i) with j|j
    · exact bs j
    · cases j
      · exact ac
      · exact dc
  have hEq (T : Finset (Fin s × Fin s)) : Hits F T ↔ Hits (Lists B A D) T := by
    constructor
    · intro H j
      have K := H (e j)
      change Meet T (Lists B A D (e.symm (e j))) at K
      rwa [e.symm_apply_apply] at K
    · intro H j
      exact H (e.symm j)
  have htau : s≤tau F := by
    obtain ⟨T,ht,htc⟩ := exists_min_hittingSet (isUniform_allNonempty (by omega) hU)
    have hp : Hits (Lists B A D) T :=
      (hEq T).1 ((hits_eq_inter_nonempty F T).2 (mem_minimalHittingSets.mp ht).1.2)
    choose g hgT hgB using (fun i : Fin s => hp (.inl i))
    have hi : Function.Injective g := by
      intro i j eij
      by_contra ne
      exact (disjoint_left.mp (bd ne) (hgB i) (eij.symm ▸ hgB j))
    have hsub : univ.image g⊆T := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hgT i
    have H := card_le_card hsub
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin,htc] at H
    exact H
  refine ⟨F,C,hU,htau,?_,?_,?_⟩
  · rw [←canonical_eq_U,em] at cardC
    exact_mod_cast cardC
  · simpa using sizeC
  · intro T h
    exact coverC T ((minHit_congr_at F _ hEq T).1 h)

#print axioms canonical_global_upper
end XILONAI.DeficitFocus
