import WeightDecomposition

namespace XILONAI.Transversals
open Finset XILONAI.WeightedExtension
variable {α : Type*} [DecidableEq α]

theorem two_palette_shapes (P Q Z : Finset α) :
    MinHit (center P Q) Z ↔
      (∃ z∈P∩Q, {z}=Z) ∨ ∃ p∈P\Q, ∃ q∈Q\P, {p,q}=Z := by
  classical
  constructor
  · intro hm
    have minimal (Y : Finset α) (hY : Y⊆Z) (hH : Hits (center P Q) Y) : Y=Z := by
      by_contra hn
      exact ((minHit_iff_no_proper _ _).mp hm).2 Y (Finset.ssubset_iff_subset_ne.mpr ⟨hY,hn⟩) hH
    by_cases h : ∃ z∈Z, z∈P∩Q
    · obtain ⟨z,hz,hpq⟩ := h
      refine .inl ⟨z,hpq,minimal _ (singleton_subset_iff.mpr hz) ?_⟩
      intro b
      cases b
      · exact ⟨z,mem_singleton_self _,(mem_inter.mp hpq).1⟩
      · exact ⟨z,mem_singleton_self _,(mem_inter.mp hpq).2⟩
    · obtain ⟨p,hp,hP⟩ := hm.1 false
      obtain ⟨q,hq,hQ⟩ := hm.1 true
      have hpQ : p∉Q := fun hh => h ⟨p,hp,mem_inter.mpr ⟨hP,hh⟩⟩
      have hqP : q∉P := fun hh => h ⟨q,hq,mem_inter.mpr ⟨hh,hQ⟩⟩
      refine .inr ⟨p,mem_sdiff.mpr ⟨hP,hpQ⟩,q,mem_sdiff.mpr ⟨hQ,hqP⟩,
        minimal _ (insert_subset hp (singleton_subset_iff.mpr hq)) ?_⟩
      intro b
      cases b
      · exact ⟨p,mem_insert_self _ _,hP⟩
      · exact ⟨q,mem_insert_of_mem (mem_singleton_self _),hQ⟩
  · rintro (⟨z,hz,rfl⟩ | ⟨p,hp,q,hq,rfl⟩)
    · apply (private_iff _ _).mpr
      refine ⟨fun b => ?_,fun w hw => ?_⟩
      · cases b
        · exact ⟨z,mem_singleton_self _,(mem_inter.mp hz).1⟩
        · exact ⟨z,mem_singleton_self _,(mem_inter.mp hz).2⟩
      · obtain rfl := mem_singleton.mp hw
        exact ⟨false,(mem_inter.mp hz).1,fun v hv _ => mem_singleton.mp hv⟩
    · have hp' := mem_sdiff.mp hp
      have hq' := mem_sdiff.mp hq
      apply (private_iff _ _).mpr
      refine ⟨fun b => ?_,fun z hz => ?_⟩
      · cases b
        · exact ⟨p,mem_insert_self _ _,hp'.1⟩
        · exact ⟨q,mem_insert_of_mem (mem_singleton_self _),hq'.1⟩
      · rcases mem_insert.mp hz with rfl | hz
        · refine ⟨false,hp'.1,fun w hw hwp => ?_⟩
          rcases mem_insert.mp hw with hh | hh
          · exact hh
          · exact (hq'.2 ((mem_singleton.mp hh) ▸ hwp)).elim
        · obtain rfl := mem_singleton.mp hz
          refine ⟨true,hq'.1,fun w hw hwq => ?_⟩
          rcases mem_insert.mp hw with hh | hh
          · exact (hp'.2 (hh ▸ hwq)).elim
          · exact mem_singleton.mp hh

theorem two_palette_mass (P Q : Finset α) (s : ℕ) :
    combinatorialWeight s (center P Q) = ((P∩Q).card:ℝ)*(1/(s:ℝ)) +
      ((P\Q).card:ℝ)*((Q\P).card:ℝ)*(1/(s:ℝ))^2 := by
  classical
  let S := (P∩Q).image (fun z => ({z}:Finset α))
  let D := pairImages (P\Q) (Q\P) ({∅}:Finset (Finset α))
  have hi : ∀ T ∈ S, (T:Finset α).card=1 := by
    intro T hT
    obtain ⟨z,_,rfl⟩ := mem_image.mp hT
    exact card_singleton _
  have hj : ∀ T ∈ D, (T:Finset α).card=2 := by
    intro T hT
    obtain ⟨p,hp,q,hq,R,hR,rfl⟩ := (mem_pairImages _ _ _ _).mp hT
    obtain rfl := mem_singleton.mp hR
    have hne : p≠q := fun h => (mem_sdiff.mp hp).2 (h.symm ▸ (mem_sdiff.mp hq).1)
    simp [hne]
  have hdis : Disjoint S D := disjoint_left.mpr fun T hs hd => by
    have a := hi T hs
    have b := hj T hd
    omega
  have H : minimalUniverse (center P Q) = S∪D := by
    ext T
    rw [mem_minimalUniverse,two_palette_shapes,mem_union]
    simp only [S,D,mem_image,mem_pairImages,mem_singleton,exists_eq_left]
    rfl
  have HC : S.card=(P∩Q).card := card_image_of_injOn (fun p _ q _ e =>
    mem_singleton.mp (e ▸ mem_singleton_self p))
  have HD : D.card=(P\Q).card*(Q\P).card := by
    unfold D
    have hd : Disjoint (P\Q) (Q\P) := sdiff_disjoint.mono_right sdiff_subset
    rw [pairImages_card _ _ _ hd (by simp),card_singleton,mul_one]
  rw [combinatorialWeight,H,sum_union hdis]
  calc
    _ = (∑ _T ∈ S, (1/(s:ℝ)))+(∑ _T ∈ D, (1/(s:ℝ))^2) := by
      congr 1
      · exact sum_congr rfl fun T hT => by simp [absoluteWeight,hi T hT]
      · exact sum_congr rfl fun T hT => by simp [absoluteWeight,hj T hT]
    _ = _ := by simp [sum_const,nsmul_eq_mul,HC,HD,Nat.cast_mul]

#print axioms two_palette_mass
end XILONAI.Transversals
