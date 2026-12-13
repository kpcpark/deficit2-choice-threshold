import FiniteSReplay
namespace XILONAI.FiniteS
set_option autoImplicit false

theorem finish_lookup (left z : Array ℕ) (hz : z.size=32) (j : ℕ) :
    (finish left z)[j]?.getD 0 =
      if j∈singles then left[j.log2]?.getD 0 else z[j]?.getD 0 := by
  let f := fun (arr : Array ℕ) (i : ℕ) => arr.set! (2^i) (left[i]?.getD 0)
  have E : ∀ i : Fin 5, (2^i.val).log2=i.val ∧ 2^i.val<32 := by decide
  have H (l : List ℕ) (z : Array ℕ) (sz : z.size=32) (hli : ∀ i∈l,i<5) :
      (l.foldl f z)[j]?.getD 0 =
        if j∈l.map (fun i => 2^i) then left[j.log2]?.getD 0 else z[j]?.getD 0 := by
    induction l generalizing z with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons,ih]
      · simp only [List.map_cons,List.mem_cons]
        by_cases e : 2^i=j
        · subst j
          have K := E ⟨i,hli i (by simp)⟩
          change (2^i).log2=i ∧ 2^i<32 at K
          simp [f,K.1,Array.set!_eq_setIfInBounds,sz,K.2]
        · simp [f,e,Ne.symm e,Array.set!_eq_setIfInBounds]
      · simp [f,sz]
      · intro t ht
        exact hli t (by simp [ht])
  have ES : (List.range 5).map (fun i => 2^i) = singles := by decide
  rw [←ES]
  exact H _ _ hz (fun i hi => List.mem_range.mp hi)

theorem replay_lookup (u : ℕ → ℕ) (ks : List ℕ) (left z : Array ℕ)
    (hleft : left.size=5) (hz : z.size=32) (hn : ks.Nodup)
    (hk : ∀ k∈ks,k<32 ∧ k∉singles)
    (hr : ∀ i : Fin 5, left[i.val]?.getD 0 =
      u (2^i.val) + ((ks.filter (fun k => k.testBit i.val)).map u).sum)
    (hinit : ∀ k∈ks,z[k]?.getD 0=0) (j : ℕ) :
    (replay u ks left z)[j]?.getD 0 =
      if j∈singles ∨ j∈ks then u j else z[j]?.getD 0 := by
  induction ks generalizing left z with
  | nil =>
    rw [replay,finish_lookup left z hz]
    by_cases hj : j∈singles
    · simp only [hj,true_or,if_true]
      have S : ∀ m : Fin 32,m.val∈singles → m.val.log2<5 ∧ 2^m.val.log2=m.val := by decide
      have j32 : j<32 := by simp [singles] at hj; omega
      obtain ⟨h5,he⟩ := S ⟨j,j32⟩ hj
      change j.log2<5 at h5
      change 2^j.log2=j at he
      simpa only [List.filter_nil,List.map_nil,List.sum_nil,Nat.add_zero,he] using hr ⟨j.log2,h5⟩
    · simp [hj]
  | cons k ks ih =>
    have HN := List.nodup_cons.mp hn
    have Hk := hk k (by simp)
    have HK (n : ℕ) (hn : n=u k) :
        ∀ i : Fin 5, (consume k n left)[i.val]?.getD 0 =
          u (2^i.val) + ((ks.filter (fun k => k.testBit i.val)).map u).sum := by
      intro i
      rw [consume_lookup k n left hleft i,hr,hn]
      cases hi : k.testBit i.val <;> simp [hi,List.filter_cons] <;> omega
    by_cases h0 : u k=0
    · rw [replay,if_pos h0,ih left z hleft hz HN.2 (fun t ht => hk t (by simp [ht]))]
      · by_cases e : j=k
        · subst j
          simp [Hk.2,HN.1,hinit k (by simp),h0]
        · simp [e]
      · intro i
        cases hh : k.testBit i.val <;> simpa [List.filter_cons,hh,h0] using hr i
      · intro t ht
        exact hinit t (by simp [ht])
    · rw [replay,if_neg h0,ih _ _ (by rw [consume_size,hleft]) (by simp [hz]) HN.2
        (fun t ht => hk t (by simp [ht])) (HK _ rfl)]
      · by_cases e : j=k
        · subst j
          simp [Hk.2,HN.1,Array.set!_eq_setIfInBounds,hz,Hk.1]
        · simp [e,Ne.symm e,Array.set!_eq_setIfInBounds]
      · intro t ht
        have hne : k≠t := fun h => HN.1 (h.symm ▸ ht)
        simpa [Array.set!_eq_setIfInBounds,hne] using hinit t (by simp [ht])

#print axioms replay_lookup
end XILONAI.FiniteS
