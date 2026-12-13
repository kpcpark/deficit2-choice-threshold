import PendentMass

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

omit [Fintype ι] [DecidableEq α] in
theorem double_no_outside (B : ι → Finset α) (A D T : Finset α)
    (dbl : Double B A D T) {a : α} (ha : a ∈ T) (hao : Outside B a) : False := by
  obtain ⟨i,x,y,_,_,_,hx,hy,_,_,rest⟩ := dbl
  obtain ⟨j,hj⟩ := rest a ha (fun h => hao i (h.symm ▸ hx)) (fun h => hao i (h.symm ▸ hy))
  exact hao j hj.1

theorem oneA_geometry (B : ι → Finset α) (A D T : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (ht : T ∈ oneATargets B A D) :
    Regular B A D T ∧ T.card = Fintype.card ι + 1 := by
  classical
  obtain ⟨hm,a,ha,_,hao,unique⟩ := (mem_oneATargets_iff B A D T bd hAD).mp ht
  have reg := (classify B A D T bd hm).resolve_right (fun h => double_no_outside B A D T h ha hao)
  have he : T.filter (Outside B) = {a} := by
    ext z
    constructor
    · intro hz
      exact mem_singleton.mpr (unique z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
    · intro hz
      have hza := mem_singleton.mp hz
      subst z
      exact mem_filter.mpr ⟨ha,hao⟩
  have hc := regular_card_eq B A D T bd reg
  simp only [he,card_singleton] at hc
  exact ⟨reg,by omega⟩

theorem has_omitted [DecidableEq ι] (B : ι → Finset α) (A D R T : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hR : R.card = Fintype.card ι)
    (inc : R ⊆ T) (reg : Regular B A D T) {a : α} (ha : a ∈ R)
    (hao : Outside B a) : ∃ j, Disjoint R (B j) := by
  classical
  have hc := omitted_eq_exterior B A D R T bd hR inc reg
  have hp : 0 < (R.filter (Outside B)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hao⟩⟩
  rw [← hc] at hp
  obtain ⟨j,hj⟩ := card_pos.mp hp
  exact ⟨j,(mem_filter.mp hj).2⟩

theorem extension_insert (R T : Finset α)
    (hR : R.card = Fintype.card ι) (hc : T.card = Fintype.card ι+1)
    (inc : R ⊆ T) {z : α} (hz : z ∈ T) (hn : z ∉ R) :
    insert z R = T := by
  apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hz,inc⟩)
  rw [card_insert_of_notMem hn,hR,hc]

noncomputable def extensions (S : Finset (Finset α)) (R : Finset α) : Finset (Finset α) :=
  S.filter (R ⊆ ·)

@[simp] theorem mem_extensions (S : Finset (Finset α)) (R T : Finset α) :
    T ∈ extensions S R ↔ T ∈ S ∧ R ⊆ T := by simp [extensions]

theorem normal_extension_bound [DecidableEq ι]
    (B : ι → Finset α) (A D R : Finset α) (a d0 : α) (p : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (ha : a ∈ R) (hao : Outside B a) (haA : a ∈ A)
    (hP : ∀ j, (withoutColor B d0 j \ A).card ≤ p) :
    (extensions (pendentNormal B A D d0) R).card ≤ p := by
  classical
  let S := extensions (pendentNormal B A D d0) R
  change S.card ≤ p
  by_cases hs : S.Nonempty
  · obtain ⟨T,ht⟩ := hs
    obtain ⟨htn,inc⟩ := (mem_extensions _ R T).mp ht
    have reg := (oneA_geometry B A D T bd hAD ((mem_pendentNormal B A D T d0).mp htn).1).1
    obtain ⟨j,miss⟩ := has_omitted B A D R T bd hR inc reg ha hao
    have hh : S.card ≤ (withoutColor B d0 j \ A).card := by
      apply one_exterior_injection B R _ S j miss hR
      intro U hu
      obtain ⟨hun,incu⟩ := (mem_extensions _ R U).mp hu
      obtain ⟨uone,ud0⟩ := (mem_pendentNormal B A D U d0).mp hun
      obtain ⟨ru,cu⟩ := oneA_geometry B A D U bd hAD uone
      have pa := exterior_private_A B A D U hAD ru (incu ha) haA hao
      obtain ⟨z,hz,hpj⟩ := ru.1 j
      have hz0 : z ≠ d0 := fun h => ud0 (h ▸ hz)
      have hza : z ∉ A := fun h => hao j ((pa.2 z hz h) ▸ hpj.1)
      exact ⟨incu,cu.le,z,hz,hpj.1,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz0,hpj.1⟩,hza⟩⟩
    exact hh.trans (hP j)
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp

theorem special_extension_bound [DecidableEq ι]
    (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d0 : α) (q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hR : R.card = Fintype.card ι) (ha : a ∈ R)
    (hq : 0 < q) (hQ : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ q) :
    (extensions (pendentSpecial B A D i a d0) R).card ≤ q := by
  classical
  let S := extensions (pendentSpecial B A D i a d0) R
  change S.card ≤ q
  by_cases hdr : d0 ∈ R
  · by_cases hs : S.Nonempty
    · obtain ⟨T,ht⟩ := hs
      obtain ⟨hts,inc⟩ := (mem_extensions _ R T).mp ht
      have h1 := ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp hts).1
      have reg := (oneA_geometry B A D T bd hAD h1).1
      obtain ⟨j,miss⟩ := has_omitted B A D R T bd hR inc reg ha hao
      have hji : j ≠ i := fun h => disjoint_left.mp miss hdr (h.symm ▸ hdi)
      have hh : S.card ≤ (neutralBlocks B A D j).card := by
        apply one_exterior_injection B R _ S j miss hR
        intro U hu
        obtain ⟨hus,incu⟩ := (mem_extensions _ R U).mp hu
        obtain ⟨uone,_,_,pd⟩ := (mem_pendentSpecial_iff B A D U i a d0 bd hAD hdi hdD hao haA).mp hus
        obtain ⟨ru,cu⟩ := oneA_geometry B A D U bd hAD uone
        have pa := exterior_private_A B A D U hAD ru (incu ha) haA hao
        obtain ⟨z,hz,hpj⟩ := ru.1 j
        have hza : z ∉ A := fun h => hao j ((pa.2 z hz h) ▸ hpj.1)
        have hzd : z ∉ D := fun h => disjoint_left.mp miss hdr ((pd.2 z hz h) ▸ hpj.1)
        exact ⟨incu,cu.le,z,hz,hpj.1,mem_sdiff.mpr ⟨hpj.1,by simp [hza,hzd]⟩⟩
      exact hh.trans (hQ j hji)
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp
  · have hh : S ⊆ {insert d0 R} := by
      intro T ht
      obtain ⟨ht,inc⟩ := (mem_extensions _ R T).mp ht
      obtain ⟨h1,_,hdT,_⟩ := (mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp ht
      exact mem_singleton.mpr (extension_insert R T hR (oneA_geometry B A D T bd hAD h1).2 inc hdT hdr).symm
    exact (card_le_card hh).trans (by simpa using (show 1 ≤ q by omega))

/-- The two positive-weight families cannot both extend the same right
    list: a special extension forces the distinguished D color. -/
theorem normal_special_exclusive [DecidableEq ι]
    (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d0 : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hR : R.card = Fintype.card ι)
    (hpivot : ∀ z ∈ B i, z ∈ D → z=d0) :
    ¬ ((extensions (pendentNormal B A D d0) R).Nonempty ∧
       (extensions (pendentSpecial B A D i a d0) R).Nonempty) := by
  rintro ⟨⟨U,hu⟩,⟨T,ht⟩⟩
  obtain ⟨hun,incu⟩ := (mem_extensions _ R U).mp hu
  obtain ⟨hts,inct⟩ := (mem_extensions _ R T).mp ht
  obtain ⟨uone,ud0⟩ := (mem_pendentNormal B A D U d0).mp hun
  obtain ⟨tone,_,hdT,pd⟩ := (mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp hts
  have hdr : d0 ∉ R := fun h => ud0 (incu h)
  obtain ⟨rt,_⟩ := oneA_geometry B A D T bd hAD tone
  have missD : Disjoint R D := disjoint_left.mpr fun z hz hzD => hdr ((pd.2 z (inct hz) hzD) ▸ hz)
  have missI : Disjoint R (B i) := by
    apply disjoint_left.mpr
    intro z hz hzi
    obtain ⟨v,_,hp⟩ := rt.1 i
    have ee := (hp.2 z (inct hz) hzi).trans (hp.2 d0 hdT hdi).symm
    exact hdr (ee ▸ hz)
  have hum := ((mem_oneATargets_iff B A D U bd hAD).mp uone).1
  obtain ⟨z,hzu,hzD⟩ := hum.1 (.inr true)
  have hzr : z ∉ R := fun h => disjoint_left.mp missD h hzD
  have eu := extension_insert R U hR (oneA_geometry B A D U bd hAD uone).2 incu hzu hzr
  obtain ⟨w,hwu,hwi⟩ := hum.1 (.inl i)
  have hw : w ∈ insert z R := eu.symm ▸ hwu
  have hwz := (mem_insert.mp hw).resolve_right (fun h => disjoint_left.mp missI h hwi)
  have hzi : z ∈ B i := hwz ▸ hwi
  exact ud0 ((hpivot z hzi hzD) ▸ hzu)

theorem ordinary_part_zero_outside (B : ι → Finset α) (A D T : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (p : ℝ) {a : α} (ha : a ∈ T) (hao : Outside B a) :
    ordinaryWeight B A D 1 0 0 0 (fun _ => 1/p) T = 0 := by
  classical
  have h0 : T ∉ bothChoices B A D := by
    intro ht
    have h : T ∈ choiceSets B := (mem_filter.mp ht).1
    obtain ⟨j,hj⟩ := ((mem_choiceSets_iff B bd T).mp h).2 a ha
    exact hao j hj
  have hb (i : ι) : T ∉ doubledAt B A D i := by
    intro ht
    obtain ⟨_,x,hx,y,hy,hxy,hxi,hyi,pa,pd,rest⟩ :=
      (mem_doubledAt_iff B A D T i bd hAD).mp ht
    exact double_no_outside B A D T ⟨i,x,y,hx,hy,hxy,hxi,hyi,pa,pd,rest⟩ ha hao
  simp [ordinaryWeight,classWeight,h0,hb]

theorem pendent_exterior_right_capacity [DecidableEq ι]
    (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d0 : α) (p q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hR : R.card = Fintype.card ι) (ha : a ∈ R) (hp : 0 < p) (hq : 0 < q)
    (hpivot : ∀ z ∈ B i, z ∈ D → z=d0)
    (hP : ∀ j, (withoutColor B d0 j \ A).card ≤ p)
    (hQ : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ q) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      pendentWeight B A D i a d0 (p:ℝ) (q:ℝ) T else 0) ≤ 1 := by
  classical
  let N := extensions (pendentNormal B A D d0) R
  let S := extensions (pendentSpecial B A D i a d0) R
  have subN : N ⊆ targetUniverse B A D := by
    intro T ht
    have h := ((mem_pendentNormal B A D T d0).mp ((mem_extensions _ R T).mp ht).1).1
    simp [targetUniverse,h]
  have subS : S ⊆ targetUniverse B A D := by
    intro T ht
    have h := ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp
      ((mem_extensions _ R T).mp ht).1).1
    simp [targetUniverse,h]
  have he : (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      pendentWeight B A D i a d0 (p:ℝ) (q:ℝ) T else 0) =
      (N.card:ℝ)*(1/(p:ℝ))+(S.card:ℝ)*(1/(q:ℝ)) := by
    rw [← sum_classWeight _ _ subN,← sum_classWeight _ _ subS, ← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    by_cases h : R ⊆ T
    · rw [if_pos h,pendentWeight,ordinary_part_zero_outside B A D T bd hAD p (h ha) hao]
      simp [pendentExteriorWeight,classWeight,N,S,h]
    · simp [classWeight,N,S,h]
  rw [he]
  have hn := normal_extension_bound B A D R a d0 p bd hAD hR ha hao haA hP
  have hs := special_extension_bound B A D R i a d0 q bd hAD hdi hdD hao haA hR ha hq hQ
  have he := normal_special_exclusive B A D R i a d0 bd hAD hdi hdD hao haA hR hpivot
  by_cases hn' : N.Nonempty
  · have hs' : ¬ S.Nonempty := fun h => he ⟨hn',h⟩
    rw [not_nonempty_iff_eq_empty.mp hs']
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
    have h := uniform_mass_of_card_le N p hp hn
    simpa [nsmul_eq_mul] using h
  · rw [not_nonempty_iff_eq_empty.mp hn']
    simp only [card_empty,Nat.cast_zero,zero_mul,zero_add]
    have h := uniform_mass_of_card_le S q hq hs
    simpa [nsmul_eq_mul] using h

/-- Any other exterior color has zero load, since the nonzero
    exterior-weight classes contain only the designated exterior. -/
theorem other_exterior_right_load_zero [DecidableEq ι]
    (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d0 z : α) (p q : ℝ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (he : exteriorPalette B A = {a}) (hz : z ∈ R) (hzo : Outside B z) (hne : z ≠ a) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      pendentWeight B A D i a d0 p q T else 0) = 0 := by
  classical
  apply sum_eq_zero
  intro T ht
  by_cases inc : R ⊆ T
  · have hn : T ∉ oneATargets B A D := by
      intro hh
      obtain ⟨_,b,_,hbA,hbo,unique⟩ := (mem_oneATargets_iff B A D T bd hAD).mp hh
      have hb : b ∈ exteriorPalette B A := (mem_exteriorPalette B A b).mpr ⟨hbA,hbo⟩
      rw [he,mem_singleton] at hb
      exact hne ((unique z (inc hz) hzo).trans hb)
    have hN : T ∉ pendentNormal B A D d0 := fun h =>
      hn ((mem_pendentNormal B A D T d0).mp h).1
    have hS : T ∉ pendentSpecial B A D i a d0 := fun h =>
      hn ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp h).1
    rw [if_pos inc,pendentWeight,ordinary_part_zero_outside B A D T bd hAD p (inc hz) hzo]
    simp [pendentExteriorWeight,classWeight,hN,hS]
  · simp [inc]

/-- All right lists containing an exterior color satisfy unit capacity. -/
theorem pendent_any_exterior_capacity [DecidableEq ι]
    (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d0 : α) (p q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (he : exteriorPalette B A = {a}) (hR : R.card = Fintype.card ι)
    (hp : 0 < p) (hq : 0 < q)
    (hpivot : ∀ z ∈ B i, z ∈ D → z=d0)
    (hP : ∀ j, (withoutColor B d0 j \ A).card ≤ p)
    (hQ : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ q)
    (hout : ∃ z ∈ R, Outside B z) :
    (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      pendentWeight B A D i a d0 (p:ℝ) (q:ℝ) T else 0) ≤ 1 := by
  obtain ⟨z,hz,hzo⟩ := hout
  by_cases h : z=a
  · exact pendent_exterior_right_capacity B A D R i a d0 p q bd hAD hdi hdD hao haA
      hR (h ▸ hz) hp hq hpivot hP hQ
  · rw [other_exterior_right_load_zero B A D R i a d0 z p q bd hAD hdi hdD hao haA he hz hzo h]
    norm_num

#print axioms normal_extension_bound
#print axioms special_extension_bound
#print axioms normal_special_exclusive
#print axioms pendent_exterior_right_capacity
#print axioms other_exterior_right_load_zero
#print axioms pendent_any_exterior_capacity
end XILONAI.Transversals
