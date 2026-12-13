import PairGeometry
namespace XILONAI.FiniteTypeC
set_option autoImplicit false

theorem pairOf_saturate (s : ℕ) (l : List Row) :
    (l.map (saturate s)).map pairOf=l.map pairOf := by
  rw [List.map_map]; rfl

theorem saturated_pairwise (s : ℕ) {l : List Row} (h : l.Pairwise rowLE) :
    (l.map (saturate s)).Pairwise rowLE := by
  rw [List.pairwise_map]
  apply h.imp
  intro a b hab
  unfold rowLE at *
  rcases hab with h | ⟨hu,hv|⟨hv,hg⟩⟩
  · exact .inl h
  · exact .inr ⟨hu,.inl hv⟩
  · right
    refine ⟨hu,Or.inr ⟨hv,?_⟩⟩
    change a.u+a.v-s ≤ b.u+b.v-s
    rw [hu,hv]

theorem pairScore_perm (s : ℕ) {l r : List Row} (h : l.Perm r) :
    pairScore s (moment s l)=pairScore s (moment s r) := by
  simp only [pairScore,moment,h.length_eq,U_perm h,V_perm h,PA_perm s h,PD_perm s h,N_perm s h,E_perm s h]

theorem saturate_swap (s : ℕ) (l : List Row) :
    (l.map Row.swap).map (saturate s)=(l.map (saturate s)).map Row.swap := by
  simp only [List.map_map]
  congr 1
  funext x
  simp [Function.comp_def,Row.swap,saturate,Nat.add_comm]

theorem pairScore_swap (s : ℕ) (l : List Row) :
    pairScore s (moment s (l.map Row.swap))=pairScore s (moment s l) := by
  simp only [pairScore,moment,List.length_map,U_swap,V_swap,PA_swap,PD_swap,N_swap,E_swap]
  ring

theorem below_pair_or_restore (s j : ℕ) (allowed : List (List (ℕ×ℕ))) (l : List Row)
    (h₆ : 6≤s) (h₁₇ : s≤17)
    (hn : l.length=s) (hr : ∀ x∈l,x.Valid s)
    (hU : U l≤s) (hV : V l≤s) (hJ : j≤s-max (U l) (V l))
    (hm : s≤U l+V l) (hq : pairScore s (moment s (l.map (saturate s)))≤pairThreshold s)
    (hp : checkPairs s allowed=true) (hrestore : allowed.all (restoreProfile s)=true) :
    limit s < scaledScore s j l ∨ exceptions s j (sortRows (orient l))=true := by
  have oriented (p : List Row) (hN : p.length=s) (hR : ∀ x∈p,x.Valid s)
      (hu : U p≤s) (hv : V p≤s) (hO : U p≤V p) (hj : j≤s-max (U p) (V p))
      (hm' : s≤U p+V p)
      (hq' : pairScore s (moment s (p.map (saturate s)))≤pairThreshold s) :
      limit s < scaledScore s j p ∨ exceptions s j (sortRows p)=true := by
    have H := sort_perm p
    have hlen : (sortRows p).length=s := H.length_eq.trans hN
    have hsat : ∀ x∈(sortRows p).map (saturate s),x.Valid s ∧ x.g=x.u+x.v-s := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ⟨saturate_valid s y (hR y (H.mem_iff.mp hy)),rfl⟩
    have Q := pair_certificate s allowed ((sortRows p).map (saturate s)) h₆ h₁₇
      (by simpa using hlen) hsat (saturated_pairwise s (sort_pairwise p))
      (by simpa only [U_saturate,U_perm H] using hu)
      (by simpa only [V_saturate,V_perm H] using hv)
      (by simpa only [U_saturate,V_saturate,U_perm H,V_perm H] using hO)
      (by simpa only [U_saturate,V_saturate,U_perm H,V_perm H] using hm') hp
    rw [pairScore_perm s (H.map (saturate s)),pairOf_saturate] at Q
    have K := Q.resolve_left (not_lt_of_ge hq')
    have A := List.all_eq_true.mp hrestore _ K
    have J := restoreProfile_sound s j (sortRows p) (fun x hx => hR x (H.mem_iff.mp hx))
      (by simpa only [U_perm H,V_perm H] using hO)
      (by simpa only [U_perm H,V_perm H] using hj) A
    simpa only [score_perm s j H] using J
  unfold orient
  split
  · rename_i h
    exact oriented l hn hr hU hV h hJ hm hq
  · rename_i h
    have H := oriented (l.map Row.swap) (by simpa using hn)
      (fun r hr' => by
        obtain ⟨q,hq₁,rfl⟩ := List.mem_map.mp hr'
        exact (row_swap_valid s q).mpr (hr q hq₁))
      (by simpa only [U_swap] using hV) (by simpa only [V_swap] using hU)
      (by simpa only [U_swap,V_swap] using le_of_lt (lt_of_not_ge h))
      (by simpa only [U_swap,V_swap,max_comm] using hJ)
      (by simpa only [U_swap,V_swap,add_comm] using hm)
      (by simpa only [saturate_swap,pairScore_swap] using hq)
    simpa only [score_swap] using H

#print axioms below_pair_or_restore
end XILONAI.FiniteTypeC
