import Mathlib.Data.Finset.Card

namespace XILONAI.Transversals
open Finset

variable {ι α : Type*} [DecidableEq α]

def Meet (T S : Finset α) : Prop := ∃ x ∈ T, x ∈ S

def Private (T S : Finset α) (x : α) : Prop :=
  x ∈ S ∧ ∀ y ∈ T, y ∈ S → y = x

def Lists (B : ι → Finset α) (A D : Finset α) : Sum ι Bool → Finset α
  | .inl i => B i
  | .inr false => A
  | .inr true => D

def Hits (F : ι → Finset α) (T : Finset α) : Prop :=
  ∀ i, Meet T (F i)

def MinHit (F : ι → Finset α) (T : Finset α) : Prop :=
  Hits F T ∧ ∀ x ∈ T, ¬ Hits F (T.erase x)

theorem minHit_iff_no_proper (F : ι → Finset α) (T : Finset α) :
    MinHit F T ↔ Hits F T ∧ ∀ U ⊂ T, ¬ Hits F U := by
  classical
  constructor
  · rintro ⟨hit,hmin⟩
    refine ⟨hit,fun U hU hhit => ?_⟩
    obtain ⟨hu,hne⟩ := Finset.ssubset_iff_subset_ne.mp hU
    have hex : ∃ x ∈ T, x ∉ U := by
      by_contra! h
      exact hne (Subset.antisymm hu h)
    obtain ⟨x,hx,hxu⟩ := hex
    apply hmin x hx
    intro i
    obtain ⟨y,hy,hyi⟩ := hhit i
    refine ⟨y,mem_erase.mpr ⟨fun h => hxu (h ▸ hy),hu hy⟩,hyi⟩
  · rintro ⟨hit,hmin⟩
    exact ⟨hit,fun x hx => hmin _ (erase_ssubset hx)⟩

theorem private_iff (F : ι → Finset α) (T : Finset α) :
    MinHit F T ↔ Hits F T ∧ ∀ x ∈ T, ∃ i, Private T (F i) x := by
  classical
  constructor
  · rintro ⟨hit, minimal⟩
    refine ⟨hit, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, ¬ Meet (T.erase x) (F i) := by
      simpa only [Hits, not_forall] using minimal x hx
    have unique : ∀ y ∈ T, y ∈ F i → y = x := by
      intro y hy hyi
      by_contra hn
      exact hi ⟨y, mem_erase.mpr ⟨hn,hy⟩,hyi⟩
    obtain ⟨y, hy, hyi⟩ := hit i
    exact ⟨i, unique y hy hyi ▸ hyi, unique⟩
  · rintro ⟨hit, privateL⟩
    refine ⟨hit, fun x hx smaller => ?_⟩
    obtain ⟨i, _, hi⟩ := privateL x hx
    obtain ⟨y, hy, hyi⟩ := smaller i
    exact (mem_erase.mp hy).1 (hi y (mem_erase.mp hy).2 hyi)

variable (B : ι → Finset α) (A D T : Finset α)

def Regular : Prop :=
  (∀ i, ∃ x ∈ T, Private T (B i) x) ∧
  ∀ x ∈ T, (∀ i, x ∉ B i) → Private T A x ∨ Private T D x

def Double : Prop :=
  ∃ (i : ι) (x y : α),
    x ∈ T ∧ y ∈ T ∧ x ≠ y ∧
    x ∈ B i ∧ y ∈ B i ∧ Private T A x ∧ Private T D y ∧
    ∀ z ∈ T, z ≠ x → z ≠ y → ∃ j, Private T (B j) z

private theorem private_alternative (h : MinHit (Lists B A D) T) (x : α) (hx : x ∈ T) :
    (∃ i, Private T (B i) x) ∨ Private T A x ∨ Private T D x := by
  obtain ⟨i, hi⟩ := (private_iff _ _).mp h |>.2 x hx
  rcases i with i | i
  · exact Or.inl ⟨i,hi⟩
  · cases i
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

omit [DecidableEq α] in
private theorem not_private_block_of_pair
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    {i : ι} {x y : α} (hxy : x ≠ y) (hy : y ∈ T)
    (hxi : x ∈ B i) (hyi : y ∈ B i) :
    ¬ ∃ j, Private T (B j) x := by
  rintro ⟨j, hxj, un⟩
  by_cases hij : i = j
  · subst j
    exact hxy ((un y hy hyi).symm)
  · exact disjoint_left.mp (disj hij) hxi hxj

private theorem double_rest (h : MinHit (Lists B A D) T)
    {x y : α} (ha : Private T A x) (hd : Private T D y) :
    ∀ z ∈ T, z ≠ x → z ≠ y → ∃ i, Private T (B i) z := by
  intro z hz hzx hzy
  rcases private_alternative B A D T h z hz with hh | hh | hh
  · exact hh
  · exact False.elim (hzx (ha.2 z hz hh.1))
  · exact False.elim (hzy (hd.2 z hz hh.1))

/-- Classification for arbitrary finite disjoint blocks and two disjoint centers. -/
theorem classify (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (h : MinHit (Lists B A D) T) : Regular B A D T ∨ Double B A D T := by
  classical
  by_cases hh : ∃ i x y, x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ x ∈ B i ∧ y ∈ B i
  · right
    obtain ⟨i,x,y,hx,hy,hxy,hxi,hyi⟩ := hh
    have px := (private_alternative B A D T h x hx).resolve_left
      (not_private_block_of_pair B T disj hxy hy hxi hyi)
    have py := (private_alternative B A D T h y hy).resolve_left
      (not_private_block_of_pair B T disj hxy.symm hx hyi hxi)
    rcases px with pa | pd
    · have pd := py.resolve_left (fun h => hxy (pa.2 y hy h.1).symm)
      exact ⟨i,x,y,hx,hy,hxy,hxi,hyi,pa,pd,double_rest B A D T h pa pd⟩
    · have pa := py.resolve_right (fun h => hxy (pd.2 y hy h.1).symm)
      exact ⟨i,y,x,hy,hx,hxy.symm,hyi,hxi,pa,pd,double_rest B A D T h pa pd⟩
  · left
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨x, hx, hxi⟩ := h.1 (.inl i)
      refine ⟨x, hx, hxi, fun y hy hyi => ?_⟩
      by_contra hne
      exact hh ⟨i,y,x,hy,hx,hne,hyi,hxi⟩
    · intro x hx houtside
      exact (private_alternative B A D T h x hx).resolve_left
        (fun ⟨i,hi⟩ => houtside i hi.1)

/-- The two shapes suffice, provided the proposed set meets the lists. -/
theorem of_shapes (hit : Hits (Lists B A D) T)
    (shape : Regular B A D T ∨ Double B A D T) :
    MinHit (Lists B A D) T := by
  classical
  apply (private_iff _ _).mpr
  refine ⟨hit, fun z hz => ?_⟩
  rcases shape with reg | double
  · by_cases hi : ∃ i, z ∈ B i
    · obtain ⟨i, hzi⟩ := hi
      obtain ⟨x,hx,hp⟩ := reg.1 i
      have hh := hp.2 z hz hzi
      exact ⟨.inl i, hh.symm ▸ hp⟩
    · have hout i : z ∉ B i := fun hz => hi ⟨i,hz⟩
      rcases reg.2 z hz hout with ha | hd
      · exact ⟨.inr false,ha⟩
      · exact ⟨.inr true,hd⟩
  · obtain ⟨i,x,y,_,_,_,_,_,ha,hd,hrest⟩ := double
    by_cases hzx : z = x
    · exact ⟨.inr false, hzx.symm ▸ ha⟩
    by_cases hzy : z = y
    · exact ⟨.inr true, hzy.symm ▸ hd⟩
    obtain ⟨j,hj⟩ := hrest z hz hzx hzy
    exact ⟨.inl j,hj⟩

theorem minimal_iff_shapes (disj : Pairwise fun i j => Disjoint (B i) (B j)) :
    MinHit (Lists B A D) T ↔
      Hits (Lists B A D) T ∧ (Regular B A D T ∨ Double B A D T) :=
  ⟨fun h => ⟨h.1, classify B A D T disj h⟩,
   fun ⟨h,hs⟩ => of_shapes B A D T h hs⟩

#print axioms minHit_iff_no_proper
#print axioms private_iff
#print axioms minimal_iff_shapes
end XILONAI.Transversals
