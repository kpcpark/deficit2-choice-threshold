import ProfileInequalities

namespace XILONAI.LowCollision
open Finset XilonDispersed

/-- All low-energy incidences are either special or have a strictly positive
scaled gap, with the two canonical factors and no analytic side assumptions. -/
theorem geometric_canonical_gap {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hc : I.card = s) (hu : d + ∑ i ∈ I, u i = s) (hv : e + ∑ i ∈ I, v i = s)
    (hH : energy I u v d e ≤ 3) (he : e ≤ d) (hs : 18 ≤ s) :
    let r := sorted (irregularRows I u v)
    (d,e,r) ∈ special ∨ 0 < aScaled s d e r * (1-1/(s:ℝ))^s +
      bScaled s d e r * (1-2/(s:ℝ))^s := by
  intro r
  let L := irregularRows I u v
  let p := fun i => (u i,v i) ≠ (1,1)
  have hc' : L.length = (I.filter p).card := by simp [L,irregularRows,p]
  have uv : rowSum Prod.fst L + d = L.length := by
    rw [hc', rowSum]
    change (((I.filter p).toList.map (fun i => (u i,v i))).map Prod.fst).sum + d = _
    rw [List.map_map, sum_toList]
    exact irregular_balance I p u d s hc hu (fun i _ h => congrArg Prod.fst (not_not.mp h))
  have vv : rowSum Prod.snd L + e = L.length := by
    rw [hc', rowSum]
    change (((I.filter p).toList.map (fun i => (u i,v i))).map Prod.snd).sum + e = _
    rw [List.map_map, sum_toList]
    exact irregular_balance I p v e s hc hv (fun i _ h => congrArg Prod.snd (not_not.mp h))
  have hp : r.Perm L := sorted_perm L
  have ha := aScaled_nonneg (s:ℝ) (by exact_mod_cast (show 1<s by omega)) r d e
      (by rw [show rowSum Prod.fst r = rowSum Prod.fst L from (hp.map Prod.fst).sum_eq, hp.length_eq]; exact uv)
      (by rw [show rowSum Prod.snd r = rowSum Prod.snd L from (hp.map Prod.snd).sum_eq, hp.length_eq]; exact vv)
      (by rw [hp.length_eq,hc',←hc]; exact_mod_cast Finset.card_filter_le I p)
  apply geometric_certificate I u v d e s hc hu hv hH he hs
  · have hs' : (3:ℝ) ≤ s := by exact_mod_cast (show 3≤s by omega)
    have hpos : (0:ℝ) < s := by linarith
    have hh : 2/(s:ℝ)<1 := (div_lt_iff₀ hpos).2 (by linarith)
    exact pow_pos (sub_pos.mpr hh) s
  · exact canonical_ratio s (by omega)
  · exact ha

#print axioms geometric_canonical_gap
end XILONAI.LowCollision
