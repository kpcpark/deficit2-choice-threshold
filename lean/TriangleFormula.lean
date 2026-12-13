import TriangleJoin
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
open scoped Classical
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

theorem restrict_join {R U P : Finset α} (hR : R⊆P) (hU : Disjoint U P) :
    (R∪U)∩P=R := by
  ext x
  simp only [mem_union,mem_inter]
  constructor
  · rintro ⟨hx|hx,hP⟩
    · exact hx
    · exact False.elim (disjoint_left.mp hU hx hP)
  · exact fun hx => ⟨.inl hx,hR hx⟩

theorem outside_join {R U P : Finset α} (hR : R⊆P) (hU : Disjoint U P) :
    (R∪U) \ P=U := by
  ext x
  simp only [mem_union,mem_sdiff]
  constructor
  · rintro ⟨hx|hx,hP⟩
    · exact False.elim (hP (hR hx))
    · exact hx
  · exact fun hx => ⟨.inr hx,fun hp => disjoint_left.mp hU hx hp⟩

theorem centered_fiber_product (B : ι → Finset α) (D : κ → Finset α) (A R : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (hR : R∈choiceSets B) (s : ℕ) :
    (∑ T ∈ (centeredFiber B D A R).image (fun U => R∪U),absoluteWeight s T) =
      absoluteWeight s R * (∑ U ∈ centeredFiber B D A R,absoluteWeight s U) := by
  classical
  have ha := choice_inside_palette B hB hR
  have hu {U : Finset α} (h : U∈centeredFiber B D A R) : Disjoint U (palette B) :=
    residual_outside B D A R U hBD ((mem_centeredFiber _ _ _ _ _).mp h)
  rw [sum_image]
  · rw [mul_sum]
    apply sum_congr rfl
    intro U hU
    have H := (hu hU).symm.mono ha (fun _ h => h)
    unfold absoluteWeight
    rw [card_union_of_disjoint H,pow_add]
  · intro U hU V hV e
    exact (outside_join ha (hu hU)).symm.trans
      ((congrArg (fun T => T \ palette B) e).trans (outside_join ha (hu hV)))

theorem centered_weight_fibers (B : ι → Finset α) (D : κ → Finset α) (A : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D)) (s : ℕ) :
    combinatorialWeight s (centeredFamily B D A) =
      ∑ R ∈ choiceSets B, absoluteWeight s R *
        (if _ : Meet R A then combinatorialWeight s D
         else combinatorialWeight s (coreWithCenter D (A \ palette B))) := by
  classical
  unfold combinatorialWeight at ⊢
  rw [centered_universe B D A hB hBD,sum_biUnion]
  · apply sum_congr rfl
    intro R hR
    rw [centered_fiber_product B D A R hB hBD hR]
    by_cases H : Meet R A <;> simp [centeredFiber,H]
  · intro R hR R' hR' ne
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨U,hU,e⟩ := mem_image.mp ht
    obtain ⟨U',hU',e'⟩ := mem_image.mp ht'
    rw [←e] at e'
    have h1 := restrict_join (choice_inside_palette B hB hR)
      (residual_outside B D A R U hBD ((mem_centeredFiber _ _ _ _ _).mp hU))
    have h2 := restrict_join (choice_inside_palette B hB hR')
      (residual_outside B D A R' U' hBD ((mem_centeredFiber _ _ _ _ _).mp hU'))
    exact ne (h1.symm.trans ((congrArg (fun V => V∩palette B) e').symm.trans h2))

/-- The probability of a leaf transversal missing the center. -/
theorem leaf_miss_factor (B : ι → Finset α) (A : Finset α) (s : ℕ)
    (hs : 0<s) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i,(B i).card=s) :
    (∑ R ∈ (choiceSets B).filter (fun R => ¬ Meet R A),absoluteWeight s R) =
      ∏ i, (1-((B i∩A).card:ℝ)/s) := by
  classical
  have H : ((choiceSets B).filter (fun R => ¬ Meet R A)) =
      (choiceSets B).filter (fun R => Disjoint R A) := by
    ext R
    simp only [mem_filter]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨h,disjoint_left.mpr fun x hx hy => n ⟨x,hx,hy⟩⟩
    · rintro ⟨h,n⟩
      exact ⟨h,fun ⟨x,hx,hy⟩ => disjoint_left.mp n hx hy⟩
  let bs' := fun i => B i \ A
  have bD : Pairwise fun i j => Disjoint (bs' i) (bs' j) :=
    fun i j hij => (hB hij).mono sdiff_subset sdiff_subset
  have hcard : ∀ R∈choiceSets bs',R.card=Fintype.card ι :=
    fun R hR => card_choiceSet bs' bD R hR
  have hpos : (s:ℝ)≠0 := by positivity
  rw [H,←choiceSets_avoid B hB A]
  change ∑ R ∈ choiceSets bs',absoluteWeight s R = _
  calc
    _ = ∑ _R ∈ choiceSets bs',(1/(s:ℝ))^Fintype.card ι := by
      apply sum_congr rfl
      intro R hR
      rw [absoluteWeight,hcard R hR]
    _ = ∏ i,((bs' i).card:ℝ)/s := by
      rw [sum_const,nsmul_eq_mul,card_choiceSets bs' bD,prod_div_distrib,prod_const,
        card_univ,Nat.cast_prod,div_pow,one_pow,mul_one_div]
    _ = _ := by
      apply prod_congr rfl
      intro i _
      have hcardSplit := card_sdiff_add_card_inter (B i) A
      rw [bs i] at hcardSplit
      have K : ((bs' i).card:ℝ)+((B i∩A).card:ℝ)=s := by exact_mod_cast hcardSplit
      field_simp
      linarith

theorem weight_centered_formula (B : ι → Finset α) (D : κ → Finset α) (A : Finset α)
    (s : ℕ) (hs : 0<s)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D)) (bs : ∀ i,(B i).card=s) :
    let w := combinatorialWeight s D
    let v := combinatorialWeight s (coreWithCenter D (A \ palette B))
    combinatorialWeight s (centeredFamily B D A) =
      w+(v-w)*(∏ i, (1-((B i∩A).card:ℝ)/s)) := by
  classical
  intro w v
  have ht : (∑ R∈choiceSets B,absoluteWeight s R) = 1 := by
    rw [←minimal_universe_disjoint B hB,←combinatorialWeight]
    exact isolated_weight_one B s hs hB bs
  have hm := leaf_miss_factor B A s hs hB bs
  rw [centered_weight_fibers B D A hB hBD]
  change (∑ R∈choiceSets B,absoluteWeight s R*(if Meet R A then w else v)) = _
  have E (R : Finset α) :
      absoluteWeight s R*(if Meet R A then w else v) =
        absoluteWeight s R*w+(if ¬ Meet R A then absoluteWeight s R else 0)*(v-w) := by
    by_cases H : Meet R A <;> simp [H] <;> ring
  simp_rw [E]
  rw [sum_add_distrib,←sum_mul,←sum_mul,←sum_filter,ht,hm]
  ring

#print axioms weight_centered_formula
end XILONAI.WeightedExtension
