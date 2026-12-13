import Exterior

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem regular_new_outside (B : ι → Finset α) (A D R T : Finset α)
    (inc : R ⊆ T) (full : ∀ i, Meet R (B i)) (reg : Regular B A D T)
    {z : α} (hz : z ∈ T) (hzR : z ∉ R) :
    Outside B z := by
  intro i hzi
  obtain ⟨x,hx,hxi⟩ := full i
  obtain ⟨y,_,hp⟩ := reg.1 i
  have he := (hp.2 z hz hzi).trans (hp.2 x (inc hx) hxi).symm
  exact hzR (he.symm ▸ hx)

theorem no_extension_of_hit (F : ι → Finset α) (R T : Finset α)
    (hR : Hits F R) (hT : MinHit F T) (inc : R ⊆ T) : R = T := by
  by_contra hn
  exact ((minHit_iff_no_proper F T).mp hT).2 R
    (Finset.ssubset_iff_subset_ne.mpr ⟨inc,hn⟩) hR

theorem single_center_regular_card
    [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hR : R.card = Fintype.card ι)
    (full : ∀ i, Meet R (B i))
    (hin : ∀ z ∈ R, ¬ Outside B z)
    (hitA : Meet R A) (missD : Disjoint R D)
    [DecidablePred (Outside B)]
    (hS : ∀ T ∈ S, R ⊆ T ∧ Regular B A D T ∧ Meet T D) :
    S.card ≤ (D.filter (Outside B)).card := by
  classical
  obtain ⟨a,ha,haA⟩ := hitA
  have sub : S ⊆ (D.filter (Outside B)).image (fun z => insert z R) := by
    intro T ht
    obtain ⟨inc,reg,d,hd,hdD⟩ := hS T ht
    have hdr : d ∉ R := fun h => disjoint_left.mp missD h hdD
    have hdo := regular_new_outside B A D R T inc full reg hd hdr
    have ho : T.filter (Outside B) ⊆ {d} := by
      intro z hz
      obtain ⟨hzt,hzo⟩ := mem_filter.mp hz
      rcases reg.2 z hzt hzo with h | h
      · exact False.elim (hin a ha ((h.2 a (inc ha) haA).symm ▸ hzo))
      · exact mem_singleton.mpr (h.2 d hd hdD).symm
    have hcard := card_le_card ho
    simp only [card_singleton] at hcard
    have hc := regular_card_eq B A D T hB reg
    apply mem_image.mpr
    refine ⟨d,mem_filter.mpr ⟨hdD,hdo⟩,eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hd,inc⟩) ?_⟩
    rw [card_insert_of_notMem hdr,hR]
    omega
  exact (card_le_card sub).trans card_image_le

theorem single_center_double_card [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (i : ι)
    (hR : R.card = Fintype.card ι)
    (full : ∀ i, Meet R (B i))
    {a : α} (ha : a ∈ R) (haA : a ∈ A) (hai : a ∈ B i)
    (missD : Disjoint R D)
    (hS : ∀ T ∈ S, R ⊆ T ∧ Double B A D T) :
    S.card ≤ ((B i) ∩ D).card := by
  classical
  have sub : S ⊆ ((B i) ∩ D).image (fun z => insert z R) := by
    intro T ht
    obtain ⟨inc,db⟩ := hS T ht
    have hc := double_card B A D T hB (fun j => by
      obtain ⟨x,hx,hxi⟩ := full j
      exact ⟨x,inc hx,hxi⟩) db
    obtain ⟨j,x,y,_,hy,_,hxj,hyj,hpx,hpy,_⟩ := db
    have hax := hpx.2 a (inc ha) haA
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (hB hne) hai (hax.symm ▸ hxj)
    subst j
    have hyr : y ∉ R := fun h => disjoint_left.mp missD h hpy.1
    apply mem_image.mpr
    refine ⟨y,mem_inter.mpr ⟨hyj,hpy.1⟩,eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hy,inc⟩) ?_⟩
    rw [card_insert_of_notMem hyr,hR,hc]
  exact (card_le_card sub).trans card_image_le

theorem neither_center_no_double [Fintype ι]
    (B : ι → Finset α) (A D R T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hR : R.card = Fintype.card ι) (full : ∀ i, Meet R (B i))
    (missA : Disjoint R A) (missD : Disjoint R D) (inc : R ⊆ T) :
    ¬ Double B A D T := by
  intro db
  have hc := double_card B A D T hB (fun j => by
    obtain ⟨x,hx,hxi⟩ := full j
    exact ⟨x,inc hx,hxi⟩) db
  obtain ⟨i,x,y,hx,hy,hxy,_,_,hpA,hpD,_⟩ := db
  have hxr : x ∉ R := fun h => disjoint_left.mp missA h hpA.1
  have hyr : y ∉ R := fun h => disjoint_left.mp missD h hpD.1
  have hxi : x ∉ insert y R := by simp [hxy,hxr]
  have hle := card_le_card (insert_subset_iff.mpr
    ⟨hx,insert_subset_iff.mpr ⟨hy,inc⟩⟩ : insert x (insert y R) ⊆ T)
  rw [card_insert_of_notMem hxi,card_insert_of_notMem hyr,hR,hc] at hle
  omega

theorem neither_center_regular_card [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (full : ∀ i, Meet R (B i))
    (missA : Disjoint R A) (missD : Disjoint R D)
    [DecidablePred (Outside B)]
    (hS : ∀ T ∈ S, R ⊆ T ∧ Regular B A D T ∧ Meet T A ∧ Meet T D) :
    S.card ≤ (A.filter (Outside B)).card * (D.filter (Outside B)).card := by
  classical
  let EA := A.filter (Outside B)
  let ED := D.filter (Outside B)
  have he : S ⊆ (EA ×ˢ ED).image (fun p => insert p.1 (insert p.2 R)) := by
    intro T ht
    obtain ⟨inc,reg,hitA,hitD⟩ := hS T ht
    obtain ⟨x,hx,hxA⟩ := hitA
    obtain ⟨y,hy,hyD⟩ := hitD
    have hxr : x ∉ R := fun h => disjoint_left.mp missA h hxA
    have hyr : y ∉ R := fun h => disjoint_left.mp missD h hyD
    have hxy : x ≠ y := fun h => disjoint_left.mp hAD hxA (h.symm ▸ hyD)
    have hxi : x ∉ insert y R := by simp [hxy,hxr]
    have hc := (regular_card B A D T hB reg ⟨x,hx,hxA⟩ ⟨y,hy,hyD⟩).2
    have hh : insert x (insert y R) = T := by
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,inc⟩⟩)
      simpa only [card_insert_of_notMem hxi,card_insert_of_notMem hyr,hR] using hc
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_filter.mpr ⟨hxA,
      regular_new_outside B A D R T inc full reg hx hxr⟩,mem_filter.mpr ⟨hyD,
      regular_new_outside B A D R T inc full reg hy hyr⟩⟩,hh⟩
  exact (card_le_card he).trans (card_image_le.trans (by simp [EA,ED]))

/-- The probability budget of a right list with exactly one center met.
    This tolerates unequal weights as long as each is at most 1/(s-2). -/
theorem full_single_center_capacity [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (Sreg Sdbl : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (i : ι)
    (hR : R.card = Fintype.card ι) (full : ∀ i, Meet R (B i))
    (hin : ∀ z ∈ R, ¬ Outside B z)
    {a : α} (ha : a ∈ R) (haA : a ∈ A) (hai : a ∈ B i)
    (missD : Disjoint R D) [DecidablePred (Outside B)]
    (hreg : ∀ T ∈ Sreg, R ⊆ T ∧ Regular B A D T ∧ Meet T D)
    (hdbl : ∀ T ∈ Sdbl, R ⊆ T ∧ Double B A D T)
    (hout : (D.filter (Outside B)).card ≤ 1)
    (hlocal : ((B i) ∩ D).card ≤ 2)
    (s : ℕ) (hs : 6 ≤ s)
    (w : Finset α → ℝ)
    (hweight : ∀ T, T ∈ Sreg ∨ T ∈ Sdbl → w T ≤ 1/((s:ℝ)-2)) :
    (∑ T ∈ Sreg,w T) + (∑ T ∈ Sdbl,w T) < 1 := by
  have hr := (single_center_regular_card B A D R Sreg hB hR full hin ⟨a,ha,haA⟩ missD hreg).trans hout
  have hd := (single_center_double_card B A D R Sdbl hB i hR full ha haA hai missD hdbl).trans hlocal
  have hsR : (6:ℝ) ≤ s := by exact_mod_cast hs
  have h4 : 1/((s:ℝ)-2) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc (S : Finset (Finset α)) (h : ∀ T ∈ S, T ∈ Sreg ∨ T ∈ Sdbl) :
      (∑ T ∈ S,w T) ≤ (S.card:ℝ)*(1/4) := by
    calc
      _ ≤ ∑ _T ∈ S, (1:ℝ)/4 :=
        Finset.sum_le_sum (fun T ht => (hweight T (h T ht)).trans h4)
      _ = _ := by simp [nsmul_eq_mul]
  have lr := hc Sreg (fun _ h => Or.inl h)
  have ld := hc Sdbl (fun _ h => Or.inr h)
  have hrR : (Sreg.card:ℝ) ≤ 1 := by exact_mod_cast hr
  have hdR : (Sdbl.card:ℝ) ≤ 2 := by exact_mod_cast hd
  linarith

theorem hit_both_full_eq (B : ι → Finset α) (A D R T : Finset α)
    (full : ∀ i, Meet R (B i)) (hitA : Meet R A) (hitD : Meet R D)
    (inc : R ⊆ T) (minimal : MinHit (Lists B A D) T) : R = T := by
  apply no_extension_of_hit (Lists B A D) R T _ minimal inc
  intro i
  rcases i with i | i
  · exact full i
  · cases i
    · exact hitA
    · exact hitD

theorem neither_center_unique [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (full : ∀ i, Meet R (B i))
    (missA : Disjoint R A) (missD : Disjoint R D)
    [DecidablePred (Outside B)]
    (outA : (A.filter (Outside B)).card ≤ 1) (outD : (D.filter (Outside B)).card ≤ 1)
    (hS : ∀ T ∈ S, R ⊆ T ∧ MinHit (Lists B A D) T) : S.card ≤ 1 := by
  have hr : ∀ T ∈ S, R ⊆ T ∧ Regular B A D T ∧ Meet T A ∧ Meet T D := by
    intro T ht
    obtain ⟨inc,hm⟩ := hS T ht
    have hc := (classify B A D T hB hm).resolve_right
      (neither_center_no_double B A D R T hB hR full missA missD inc)
    exact ⟨inc,hc,hm.1 (.inr false),hm.1 (.inr true)⟩
  have hc := neither_center_regular_card B A D R S hB hAD hR full missA missD hr
  exact hc.trans (by simpa using Nat.mul_le_mul outA outD)

/-- The regular/doubled split can be made from minimality itself;
    no external enumeration of targets is assumed. -/
theorem one_center_minimal_capacity [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (i : ι)
    (hR : R.card = Fintype.card ι) (full : ∀ i, Meet R (B i))
    (hin : ∀ z ∈ R, ¬ Outside B z)
    {a : α} (ha : a ∈ R) (haA : a ∈ A) (hai : a ∈ B i)
    (missD : Disjoint R D) [DecidablePred (Outside B)]
    (hS : ∀ T ∈ S, R ⊆ T ∧ MinHit (Lists B A D) T)
    (hout : (D.filter (Outside B)).card ≤ 1) (hlocal : ((B i) ∩ D).card ≤ 2)
    (s : ℕ) (hs : 6 ≤ s) (w : Finset α → ℝ)
    (hweight : ∀ T ∈ S, w T ≤ 1/((s:ℝ)-2)) :
    (∑ T ∈ S,w T) < 1 := by
  classical
  rw [← sum_filter_add_sum_filter_not S (Regular B A D) w]
  refine full_single_center_capacity B A D R _ _ hB i hR full hin ha haA hai
    missD ?_ ?_ hout hlocal s hs w ?_
  · intro T ht
    obtain ⟨hm,hr⟩ := mem_filter.mp ht
    exact ⟨(hS _ hm).1,hr,(hS _ hm).2.1 (.inr true)⟩
  · intro T ht
    obtain ⟨hm,hn⟩ := mem_filter.mp ht
    exact ⟨(hS _ hm).1,(classify B A D T hB (hS _ hm).2).resolve_left hn⟩
  · intro T ht
    exact hweight T (ht.elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1))

#print axioms regular_new_outside
#print axioms no_extension_of_hit
#print axioms single_center_regular_card
#print axioms single_center_double_card
#print axioms neither_center_no_double
#print axioms neither_center_regular_card
#print axioms full_single_center_capacity
#print axioms hit_both_full_eq
#print axioms neither_center_unique
#print axioms one_center_minimal_capacity
end XILONAI.Transversals
