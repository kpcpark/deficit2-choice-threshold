import FiniteTFastAudit
namespace XILONAI.FiniteT
open Finset BipartiteChoice
set_option autoImplicit false

theorem normalized_term (s : ℝ) (hs : s ≠ 0) (f : ℕ → ℝ)
    (t : List ℕ) (b : ℕ) (hb : t.length≤b) :
    (t.map (fun k => f k / s)).prod * s^b = (t.map f).prod * s^(b-t.length) := by
  induction t generalizing b with
  | nil => simp
  | cons k ks ih =>
    have hb' : ks.length≤b-1 := by simp at hb; omega
    have H : b = (b-1)+1 := by simp at hb; omega
    have E : b-(k::ks).length = (b-1)-ks.length := by simp; omega
    rw [E]
    calc
      ((k::ks).map (fun i => f i/s)).prod*s^b
          = f k * ((ks.map (fun i => f i/s)).prod*s^(b-1)) := by
            simp only [List.map_cons,List.prod_cons]
            conv_lhs => rw [show s^b=s^(b-1)*s by
              nth_rw 1 [H]; rw [pow_succ]]
            field_simp
      _ = ((k::ks).map f).prod * s^((b-1)-ks.length) := by rw [ih _ hb']; simp [mul_assoc]

theorem normalized_list (s : ℝ) (hs : s ≠ 0) (f : ℕ → ℝ)
    (terms : List (List ℕ)) (b : ℕ) (hb : ∀ t∈terms,t.length≤b) :
    (terms.map (fun t => (t.map (fun k => f k / s)).prod)).sum * s^b =
      (terms.map (fun t => (t.map f).prod * s^(b-t.length))).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    rw [normalized_term s hs f t b (hb t (by simp)), ih (fun q hq => hb q (by simp [hq]))]

def coverOf {r : ℕ} (decode : ℕ → Finset (Fin r)) (t : List ℕ) : Finset (Finset (Fin r)) := (t.map decode).toFinset

theorem eval_scaled_psi {r : ℕ} (decode : ℕ → Finset (Fin r)) (s b : ℕ) (hs : 0 < s) (x : Array ℕ) (terms : List (List ℕ))
    (S : Finset (Finset (Fin r))) (J : Finset (Fin r))
    (hsets : (terms.map (coverOf decode)).toFinset = minimalCovers S J)
    (huniq : (terms.map (coverOf decode)).Nodup)
    (hterm : ∀ t∈terms,(t.map decode).Nodup)
    (hdeg : ∀ t∈terms,t.length≤b)
    (p : Finset (Fin r) → ℝ)
    (hp : ∀ t∈terms,∀ k∈t,p (decode k)=((x[k]?.getD 0 : ℕ):ℝ)/s) :
    Psi S J p * (s:ℝ)^b = (evalTerms s b x terms:ℝ) := by
  have E : (terms.map (coverOf decode)).toFinset = minimalCovers S J := hsets
  have H (t : List ℕ) (ht : t∈terms) :
      (∏ Q ∈ coverOf decode t,p Q) = (t.map (fun k => ((x[k]?.getD 0 : ℕ):ℝ)/s)).prod := by
    unfold coverOf
    rw [List.prod_toFinset _ (hterm t ht),List.map_map]
    congr 1
    exact List.map_congr_left fun k hk => hp t ht k hk
  unfold Psi
  rw [←E,List.sum_toFinset _ huniq,List.map_map]
  have C :
      (terms.map (fun t => ∏ Q∈coverOf decode t,p Q)) =
       terms.map (fun t => (t.map (fun k => ((x[k]?.getD 0 : ℕ):ℝ)/s)).prod) :=
    List.map_congr_left H
  simp only [Function.comp_def]
  rw [C, normalized_list _ (by positivity) _ _ _ hdeg]
  unfold evalTerms
  simp only [Nat.cast_list_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_list_prod,List.map_map,Function.comp_def]

#print axioms eval_scaled_psi
end XILONAI.FiniteT
