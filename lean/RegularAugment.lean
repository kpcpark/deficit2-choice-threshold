import OverlapDoubleCount

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

/-- Every added colour must be outside all blocks and must have a private
centre. Each centre must be hit by the resulting set. -/
def ValidAugmentation (B : ι → Finset α) (R A D Z : Finset α) : Prop :=
  (∀ z ∈ Z, Outside B z) ∧ Meet (R ∪ Z) A ∧ Meet (R ∪ Z) D ∧
  ∀ z ∈ Z, Private (R ∪ Z) A z ∨ Private (R ∪ Z) D z

theorem regular_aug_build (B : ι → Finset α) (A D R Z : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hR : R ∈ choiceSets B) (hZ : ValidAugmentation B R A D Z) :
    MinHit (Lists B A D) (R ∪ Z) ∧ Regular B A D (R ∪ Z) := by
  obtain ⟨hO,hA,hD,hP⟩ := hZ
  obtain ⟨hreps,hinside⟩ := (mem_choiceSets_iff B hB R).mp hR
  have hreg : Regular B A D (R ∪ Z) := by
    refine ⟨fun i => ?_,fun z hz hzo => ?_⟩
    · obtain ⟨x,hx,hp⟩ := hreps i
      refine ⟨x,mem_union_left _ hx,hp.1,fun y hy hyi => ?_⟩
      rcases mem_union.mp hy with hy | hy
      · exact hp.2 y hy hyi
      · exact ((hO y hy) i hyi).elim
    · rcases mem_union.mp hz with hz | hz
      · obtain ⟨i,hi⟩ := hinside z hz
        exact (hzo i hi).elim
      · exact hP z hz
  have H (i : Sum ι Bool) : Meet (R ∪ Z) (Lists B A D i) := by
    rcases i with i | i
    · obtain ⟨x,hx,hp⟩ := hreg.1 i
      exact ⟨x,hx,hp.1⟩
    · cases i
      · exact hA
      · exact hD
  exact ⟨of_shapes B A D _ H (.inl hreg),hreg⟩

theorem regular_aug_split (B : ι → Finset α) (A D T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hT : MinHit (Lists B A D) T) (hr : Regular B A D T) :
    ∃ R ∈ choiceSets B, ∃ Z, ValidAugmentation B R A D Z ∧ R ∪ Z = T := by
  classical
  let R := T.filter (fun z => ¬Outside B z)
  let Z := T.filter (Outside B)
  have he : R ∪ Z = T := by
    ext x; simp only [R,Z,mem_union,mem_filter]; tauto
  have hR : R ∈ choiceSets B := by
    refine (mem_choiceSets_iff B hB R).mpr ⟨fun i => ?_,fun x hx => ?_⟩
    · obtain ⟨x,hx,hp⟩ := hr.1 i
      have hh : ¬ Outside B x := fun ho => ho i hp.1
      refine ⟨x,mem_filter.mpr ⟨hx,hh⟩,hp.1,fun y hy hyi => hp.2 y (mem_filter.mp hy).1 hyi⟩
    · have hnot := (mem_filter.mp hx).2
      simpa only [Outside,not_forall,not_not] using hnot
  refine ⟨R,hR,Z,⟨fun z hz => (mem_filter.mp hz).2, ?_, ?_, ?_⟩,he⟩
  · rw [he]; exact hT.1 (.inr false)
  · rw [he]; exact hT.1 (.inr true)
  · rw [he]; intro z hz
    obtain ⟨hm,ho⟩ := mem_filter.mp hz
    exact hr.2 z hm ho

theorem regular_double_disjoint (B : ι → Finset α) (A D T : Finset α)
    (hr : Regular B A D T) (hd : Double B A D T) : False := by
  obtain ⟨i,x,y,hx,hy,hxy,hxi,hyi,_⟩ := hd
  obtain ⟨z,_,hp⟩ := hr.1 i
  exact hxy ((hp.2 x hx hxi).trans (hp.2 y hy hyi).symm)

theorem augment_unique (B : ι → Finset α) (R R' A D Z Z' : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hR : R ∈ choiceSets B) (hR' : R' ∈ choiceSets B)
    (hZ : ValidAugmentation B R A D Z) (hZ' : ValidAugmentation B R' A D Z')
    (he : R ∪ Z = R' ∪ Z') : R=R' ∧ Z=Z' := by
  have I (x : α) (hx : x∈R) : ¬Outside B x := by
    obtain ⟨i,hi⟩ := ((mem_choiceSets_iff B hB R).mp hR).2 x hx
    exact fun h => h i hi
  have I' (x : α) (hx : x∈R') : ¬Outside B x := by
    obtain ⟨i,hi⟩ := ((mem_choiceSets_iff B hB R').mp hR').2 x hx
    exact fun h => h i hi
  constructor
  · ext x; constructor
    · intro hx
      have h := mem_union_left Z hx
      rw [he] at h
      exact (mem_union.mp h).resolve_right (fun hz => I x hx (hZ'.1 x hz))
    · intro hx
      have h := mem_union_left Z' hx
      rw [←he] at h
      exact (mem_union.mp h).resolve_right (fun hz => I' x hx (hZ.1 x hz))
  · ext x; constructor
    · intro hx
      have h := mem_union_right R hx
      rw [he] at h
      exact (mem_union.mp h).resolve_left (fun hz => I' x hz (hZ.1 x hx))
    · intro hx
      have h := mem_union_right R' hx
      rw [←he] at h
      exact (mem_union.mp h).resolve_left (fun hz => I x hz (hZ'.1 x hx))

#print axioms regular_aug_split
#print axioms augment_unique
end XILONAI.Transversals
