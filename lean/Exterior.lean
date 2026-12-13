import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import CoverCapacity

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α]

def Outside (B : ι → Finset α) (z : α) : Prop := ∀ j, z ∉ B j

omit [DecidableEq α] in
theorem exterior_private_A (B : ι → Finset α) (A D T : Finset α)
    (hAD : Disjoint A D) (reg : Regular B A D T)
    {a : α} (ha : a ∈ T) (hA : a ∈ A) (hout : Outside B a) :
    Private T A a :=
  (reg.2 a ha hout).resolve_right (fun h => disjoint_left.mp hAD hA h.1)

omit [DecidableEq α] in
theorem exterior_private_D (B : ι → Finset α) (A D T : Finset α)
    (hAD : Disjoint A D) (reg : Regular B A D T)
    {d : α} (hd : d ∈ T) (hD : d ∈ D) (hout : Outside B d) :
    Private T D d :=
  (reg.2 d hd hout).resolve_left (fun h => disjoint_left.mp hAD h.1 hD)

/-- A right list with two exterior colors leaves two neutral positions. -/
theorem two_exterior_card [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hAD : Disjoint A D) (i j : ι) (hij : i ≠ j)
    (hi : Disjoint R (B i)) (hj : Disjoint R (B j))
    (hR : R.card = Fintype.card ι)
    {a d : α} (ha : a ∈ R) (hd : d ∈ R) (haA : a ∈ A) (hdD : d ∈ D)
    (hao : Outside B a) (hdo : Outside B d)
    (hS : ∀ T ∈ S, R ⊆ T ∧ Regular B A D T) :
    S.card ≤ ((B i) \ (A ∪ D)).card * ((B j) \ (A ∪ D)).card := by
  classical
  let Ni := B i \ (A ∪ D)
  let Nj := B j \ (A ∪ D)
  have he : S ⊆ (Ni ×ˢ Nj).image (fun p => insert p.1 (insert p.2 R)) := by
    intro T ht
    obtain ⟨inc,reg⟩ := hS T ht
    have hpa := exterior_private_A B A D T hAD reg (inc ha) haA hao
    have hpd := exterior_private_D B A D T hAD reg (inc hd) hdD hdo
    obtain ⟨x,hx,hxi,_⟩ := reg.1 i
    obtain ⟨y,hy,hyj,_⟩ := reg.1 j
    have neutral (k : ι) (z : α) (hz : z ∈ T) (hzk : z ∈ B k) :
        z ∈ (B k) \ (A ∪ D) := by
      have hna : z ∉ A := fun h => hao k ((hpa.2 z hz h) ▸ hzk)
      have hnd : z ∉ D := fun h => hdo k ((hpd.2 z hz h) ▸ hzk)
      exact mem_sdiff.mpr ⟨hzk, by simp [hna,hnd]⟩
    have hxy : x ≠ y := fun h => disjoint_left.mp (hB hij) hxi (h.symm ▸ hyj)
    have hxr : x ∉ R := fun h => disjoint_left.mp hi h hxi
    have hyr : y ∉ R := fun h => disjoint_left.mp hj h hyj
    have hxiR : x ∉ insert y R := by simp [hxy,hxr]
    have hT := (regular_card B A D T hB reg ⟨a,inc ha,haA⟩ ⟨d,inc hd,hdD⟩).2
    have hEq : insert x (insert y R) = T := by
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx, insert_subset_iff.mpr ⟨hy,inc⟩⟩)
      simpa only [card_insert_of_notMem hxiR,card_insert_of_notMem hyr,hR] using hT
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨neutral i x hx hxi,neutral j y hy hyj⟩,hEq⟩
  exact (card_le_card he).trans (card_image_le.trans (by simp [Ni,Nj]))

/-- The cardinality contribution of inside representatives is exactly the number of blocks. -/
theorem regular_card_eq [Fintype ι] (B : ι → Finset α) (A D T : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) (reg : Regular B A D T)
    [DecidablePred (Outside B)] :
    T.card = (T.filter (Outside B)).card + Fintype.card ι := by
  classical
  let inside := T.filter (fun z => ¬ Outside B z)
  have hc : inside.card = Fintype.card ι := by
    apply rep_card B inside disj
    · intro i
      obtain ⟨x,hx,hp⟩ := reg.1 i
      exact ⟨x,mem_filter.mpr ⟨hx,fun h => h i hp.1⟩,hp.1,
        fun z hz hzi => hp.2 z (mem_filter.mp hz).1 hzi⟩
    · intro x hx
      simpa only [Outside, not_forall, not_not] using (mem_filter.mp hx).2
  rw [← hc]
  exact (card_filter_add_card_filter_not (s := T) (Outside B)).symm

/-- Single-exterior completions: the color in the missing block determines the target. -/
theorem one_exterior_injection [Fintype ι]
    (B : ι → Finset α) (R palette : Finset α) (S : Finset (Finset α))
    (i : ι) (miss : Disjoint R (B i)) (hR : R.card = Fintype.card ι)
    (hS : ∀ T ∈ S, R ⊆ T ∧ T.card ≤ Fintype.card ι + 1 ∧
        ∃ x ∈ T, x ∈ B i ∧ x ∈ palette) :
    S.card ≤ palette.card := by
  classical
  have he : S ⊆ palette.image (fun z => insert z R) := by
    intro T ht
    obtain ⟨inc,hT,x,hx,hxi,hxp⟩ := hS T ht
    have hxr : x ∉ R := fun h => disjoint_left.mp miss h hxi
    apply mem_image.mpr
    refine ⟨x,hxp,eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,inc⟩) ?_⟩
    simpa only [card_insert_of_notMem hxr,hR] using hT
  exact (card_le_card he).trans card_image_le

/-- With one exterior witness of A and an existing witness of D, no
    additional exterior color can occur in a minimal completion. -/
theorem one_exterior_already_hits_card [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (i : ι) (miss : Disjoint R (B i)) (hR : R.card = Fintype.card ι)
    {a d : α} (ha : a ∈ R) (haA : a ∈ A) (hao : Outside B a)
    (hd : d ∈ R) (hdD : d ∈ D) (hdi : ¬ Outside B d)
    (hS : ∀ T ∈ S, R ⊆ T ∧ Regular B A D T) :
    S.card ≤ ((B i) \ A).card := by
  classical
  apply one_exterior_injection B R (B i \ A) S i miss hR
  intro T ht
  obtain ⟨inc,reg⟩ := hS T ht
  have hp := exterior_private_A B A D T hAD reg (inc ha) haA hao
  have hout : T.filter (Outside B) ⊆ {a} := by
    intro z hz
    obtain ⟨hzt,hzo⟩ := mem_filter.mp hz
    rcases reg.2 z hzt hzo with h | h
    · exact mem_singleton.mpr (hp.2 z hzt h.1)
    · exact False.elim (hdi ((h.2 d (inc hd) hdD).symm ▸ hzo))
  have hcard := card_le_card hout
  simp only [card_singleton] at hcard
  have hT := regular_card_eq B A D T hB reg
  obtain ⟨x,hx,hxi,_⟩ := reg.1 i
  have hna : x ∉ A := fun h => hao i ((hp.2 x hx h) ▸ hxi)
  exact ⟨inc,by omega,x,hx,hxi,mem_sdiff.mpr ⟨hxi,hna⟩⟩

/-- If D is missing but no exterior D witness is added, the new
    color is forced into the intersection of D and the omitted block. -/
theorem one_exterior_missing_D_card [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (i : ι) (miss : Disjoint R (B i)) (hR : R.card = Fintype.card ι)
    {a : α} (ha : a ∈ R) (haA : a ∈ A) (hao : Outside B a)
    (missD : Disjoint R D)
    (hS : ∀ T ∈ S, R ⊆ T ∧ Regular B A D T ∧ Meet T D ∧
        ∀ d ∈ T, d ∈ D → ¬ Outside B d) :
    S.card ≤ ((B i) ∩ D).card := by
  classical
  apply one_exterior_injection B R (B i ∩ D) S i miss hR
  intro T ht
  obtain ⟨inc,reg,hitD,noD⟩ := hS T ht
  have hp := exterior_private_A B A D T hAD reg (inc ha) haA hao
  have hout : T.filter (Outside B) ⊆ {a} := by
    intro z hz
    obtain ⟨hzt,hzo⟩ := mem_filter.mp hz
    rcases reg.2 z hzt hzo with h | h
    · exact mem_singleton.mpr (hp.2 z hzt h.1)
    · exact False.elim (noD z hzt h.1 hzo)
  have he := card_le_card hout
  simp only [card_singleton] at he
  have hcard := regular_card_eq B A D T hB reg
  have htcap : T.card ≤ Fintype.card ι+1 := by omega
  obtain ⟨x,hx,hxi,_⟩ := reg.1 i
  have hxr : x ∉ R := fun h => disjoint_left.mp miss h hxi
  have hEq : insert x R = T := by
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,inc⟩)
    simpa only [card_insert_of_notMem hxr,hR] using htcap
  obtain ⟨d,hdt,hdD⟩ := hitD
  have hdR : d ∉ R := fun h => disjoint_left.mp missD h hdD
  have hdx : d = x := by simpa [← hEq,hdR] using hdt
  exact ⟨inc,htcap,x,hx,hxi,mem_inter.mpr ⟨hxi,hdx ▸ hdD⟩⟩

/-- If a second exterior color is supplied, completions are indexed by
    that exterior color and a neutral color in the omitted block. -/
theorem second_exterior_card [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (i : ι) (miss : Disjoint R (B i)) (hR : R.card = Fintype.card ι)
    {a : α} (ha : a ∈ R) (haA : a ∈ A) (hao : Outside B a)
    (missD : Disjoint R D) [DecidablePred (Outside B)]
    (hS : ∀ T ∈ S, R ⊆ T ∧ Regular B A D T ∧
        ∃ d ∈ T, d ∈ D ∧ Outside B d) :
    S.card ≤ ((B i) \ (A ∪ D)).card * (D.filter (Outside B)).card := by
  classical
  let N := B i \ (A ∪ D)
  let E := D.filter (Outside B)
  have he : S ⊆ (N ×ˢ E).image (fun p => insert p.1 (insert p.2 R)) := by
    intro T ht
    obtain ⟨inc,reg,d,hdt,hdD,hdo⟩ := hS T ht
    have hpa := exterior_private_A B A D T hAD reg (inc ha) haA hao
    have hpd := exterior_private_D B A D T hAD reg hdt hdD hdo
    obtain ⟨x,hx,hxi,_⟩ := reg.1 i
    have hna : x ∉ A := fun h => hao i ((hpa.2 x hx h) ▸ hxi)
    have hnd : x ∉ D := fun h => hdo i ((hpd.2 x hx h) ▸ hxi)
    have hxd : x ≠ d := fun h => hdo i (h ▸ hxi)
    have hxr : x ∉ R := fun h => disjoint_left.mp miss h hxi
    have hdr : d ∉ R := fun h => disjoint_left.mp missD h hdD
    have hh : x ∉ insert d R := by simp [hxd,hxr]
    have hT := (regular_card B A D T hB reg ⟨a,inc ha,haA⟩ ⟨d,hdt,hdD⟩).2
    have hEq : insert x (insert d R) = T := by
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hdt,inc⟩⟩)
      simpa only [card_insert_of_notMem hh,card_insert_of_notMem hdr,hR] using hT
    exact mem_image.mpr ⟨(x,d),mem_product.mpr ⟨mem_sdiff.mpr ⟨hxi,by simp [hna,hnd]⟩,
      mem_filter.mpr ⟨hdD,hdo⟩⟩,hEq⟩
  exact (card_le_card he).trans (card_image_le.trans (by simp [N,E]))

/-- If R is contained in a regular family member with one color per block,
    and has one slot per block, its number of omitted blocks is exactly the
    number of its exterior colors. -/
theorem omitted_eq_exterior [Fintype ι] [DecidableEq ι]
    (B : ι → Finset α) (A D R T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hR : R.card = Fintype.card ι) (inc : R ⊆ T)
    (reg : Regular B A D T) [DecidablePred (Outside B)]
    [DecidablePred (fun i => Disjoint R (B i))] :
    (Finset.univ.filter fun i => Disjoint R (B i)).card = (R.filter (Outside B)).card := by
  classical
  let miss (i : ι) : Prop := Disjoint R (B i)
  let occ := Finset.univ.filter (fun i => ¬ miss i)
  let inside := R.filter (fun z => ¬ Outside B z)
  have he : occ.card = inside.card := by
    choose f hf hpf using reg.1
    have inj : Function.Injective f := by
      intro i j h
      by_contra hne
      exact disjoint_left.mp (hB hne) (hpf i).1 (h.symm ▸ (hpf j).1)
    have hEq : occ.image f = inside := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        have hn := (mem_filter.mp hi).2
        have hiR : f i ∈ R := by
          by_contra hfR
          apply hn
          refine disjoint_left.mpr fun w hwR hwi => ?_
          exact hfR ((hpf i).2 w (inc hwR) hwi ▸ hwR)
        exact mem_filter.mpr ⟨hiR, fun h => h i (hpf i).1⟩
      · intro hz
        obtain ⟨hzR,hn⟩ := mem_filter.mp hz
        obtain ⟨i,hi⟩ : ∃ i, z ∈ B i := by
          simpa only [Outside,not_forall,not_not] using hn
        refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,fun hm => ?_⟩, ?_⟩
        · exact disjoint_left.mp hm hzR hi
        · exact ((hpf i).2 z (inc hzR) hi).symm
    rw [← hEq,card_image_of_injective _ inj]
  have hi := card_filter_add_card_filter_not (s := R) (Outside B)
  have ho := card_filter_add_card_filter_not (s := Finset.univ) miss
  rw [card_univ] at ho
  change (R.filter (Outside B)).card + inside.card = R.card at hi
  change (Finset.univ.filter miss).card + occ.card = Fintype.card ι at ho
  change (Finset.univ.filter miss).card = (R.filter (Outside B)).card
  omega

/-- The two buckets for a one-exterior right list that has not hit D:
    at most two single-exterior completions and at most r double-exterior
    completions, where r is the size of the omitted neutral palette. -/
theorem one_exterior_mixed_capacity {β : Type*} (S₁ S₂ : Finset β)
    (s r M : ℕ) (hs : 6 ≤ s) (hM : 0 < M) (hprod : r*(s-2) ≤ M)
    (h₁ : S₁.card ≤ 2) (h₂ : S₂.card ≤ r) :
    (∑ _t ∈ S₁, (1:ℝ)/(s:ℝ)) + (∑ _t ∈ S₂, (1:ℝ)/(M:ℝ)) < 1 := by
  have hsR : (6:ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0:ℝ) < s := by linarith
  have hm0 : (0:ℝ) < M := by exact_mod_cast hM
  have hq0 : (0:ℝ) < (s:ℝ)-2 := by linarith
  have hp : (r:ℝ)*((s:ℝ)-2) ≤ M := by
    have hc : (↑(r*(s-2)):ℝ) ≤ M := by exact_mod_cast hprod
    simpa only [Nat.cast_mul, Nat.cast_sub (show 2 ≤ s by omega), Nat.cast_ofNat] using hc
  have hc₁ : (S₁.card:ℝ) ≤ 2 := by exact_mod_cast h₁
  have hc₂ : (S₂.card:ℝ) ≤ r := by exact_mod_cast h₂
  have hlim₁ : (S₁.card:ℝ)/s ≤ 2/s := (div_le_div_iff_of_pos_right hs0).mpr hc₁
  have hlim₂ : (S₂.card:ℝ)/M ≤ 1/((s:ℝ)-2) := by
    apply (div_le_div_iff₀ hm0 hq0).mpr
    simpa using (mul_le_mul_of_nonneg_right hc₂ hq0.le).trans hp
  have h6 : (1:ℝ)/s ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) hsR
  have h4 : (1:ℝ)/((s:ℝ)-2) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  simp only [sum_const,nsmul_eq_mul]
  rw [show (S₁.card:ℝ)*(1/(s:ℝ)) = (S₁.card:ℝ)/s by ring,
    show (S₂.card:ℝ)*(1/(M:ℝ)) = (S₂.card:ℝ)/M by ring]
  rw [show (2:ℝ)/s = 2*(1/s) by ring] at hlim₁
  linarith

/-- The tight mixed load used in the ordinary special profiles, connected
    to the two classes of actual regular minimal targets. -/
theorem one_exterior_missing_D_capacity [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (S₁ S₂ : Finset (Finset α))
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (i : ι) (miss : Disjoint R (B i)) (hR : R.card = Fintype.card ι)
    {a : α} (ha : a ∈ R) (haA : a ∈ A) (hao : Outside B a)
    (missD : Disjoint R D) [DecidablePred (Outside B)]
    (hS₁ : ∀ T ∈ S₁, R ⊆ T ∧ Regular B A D T ∧ Meet T D ∧
        ∀ d ∈ T, d ∈ D → ¬ Outside B d)
    (hS₂ : ∀ T ∈ S₂, R ⊆ T ∧ Regular B A D T ∧
        ∃ d ∈ T, d ∈ D ∧ Outside B d)
    (hlocal : ((B i) ∩ D).card ≤ 2) (hext : (D.filter (Outside B)).card ≤ 1)
    (s M : ℕ) (hs : 6 ≤ s) (hM : 0 < M)
    (hmul : ((B i) \ (A ∪ D)).card * (s-2) ≤ M) :
    (∑ _t ∈ S₁, (1:ℝ)/(s:ℝ)) + (∑ _t ∈ S₂, (1:ℝ)/(M:ℝ)) < 1 := by
  apply one_exterior_mixed_capacity S₁ S₂ s _ M hs hM hmul
  · exact (one_exterior_missing_D_card B A D R S₁ hB hAD i miss hR ha haA hao missD hS₁).trans hlocal
  · have hh := second_exterior_card B A D R S₂ hB hAD i miss hR ha haA hao missD hS₂
    exact hh.trans (by simpa using Nat.mul_le_mul_left ((B i) \ (A ∪ D)).card hext)

#print axioms two_exterior_card
#print axioms regular_card_eq
#print axioms one_exterior_already_hits_card
#print axioms one_exterior_missing_D_card
#print axioms second_exterior_card
#print axioms omitted_eq_exterior
#print axioms one_exterior_mixed_capacity
#print axioms one_exterior_missing_D_capacity
end XILONAI.Transversals
