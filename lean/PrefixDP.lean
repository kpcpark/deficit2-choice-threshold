import FiniteStats

namespace XILONAI.FiniteTypeC

def marginal (s : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | r+1, a => ((List.range (s-a+1)).map fun u => (s-u)*marginal s r (a+u)).foldr max 0

private theorem le_fold_max {n : ℕ} {l : List ℕ} (h : n∈l) :
    n≤l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · exact le_max_left _ _
    · exact (ih hh).trans (le_max_right _ _)

theorem marginal_sound (s a : ℕ) (l : List ℕ) (h : a+l.sum≤s) :
    (a+l.sum)*(l.map (s-·)).prod ≤ marginal s l.length a := by
  induction l generalizing a with
  | nil => simp [marginal]
  | cons x l ih =>
    have ha : a+x+l.sum≤s := by simp at h; omega
    have hm : (s-x)*marginal s l.length (a+x) ≤ marginal s (l.length+1) a := by
      conv_rhs => rw [marginal]
      apply le_fold_max
      refine List.mem_map.mpr ⟨x,List.mem_range.mpr (by omega),rfl⟩
    have hh := Nat.mul_le_mul_left (s-x) (ih (a+x) ha)
    simp only [List.sum_cons,List.map_cons,List.prod_cons,List.length_cons]
    calc
      _ = (s-x)*((a+x+l.sum)*(l.map (s-·)).prod) := by ring
      _ ≤ _ := hh.trans hm

def exterior (s a b j : ℕ) : ℤ :=
  (a:ℤ)*b+(j:ℤ)*((a:ℤ)+b-s)+(j:ℤ)^2

def floorF (s a b : ℕ) : ℤ :=
  ((List.range (s-max a b+1)).map (exterior s a b)).foldr min ((s:ℤ)^2)

private theorem fold_min_le {n : ℤ} {l : List ℤ} (z : ℤ) (h : n∈l) :
    l.foldr min z≤n := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | hh
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hh)

theorem floorF_sound (s a b A B j : ℕ)
    (hu : a≤A) (hv : b≤B) (hj : j≤s-max A B) :
    floorF s a b≤exterior s A B j := by
  have hm : max a b≤max A B := max_le_max hu hv
  have h₀ : floorF s a b≤exterior s a b j := by
    unfold floorF
    apply fold_min_le
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  apply h₀.trans
  have hr₁ : (a:ℤ)≤A := by exact_mod_cast hu
  have hr₂ : (b:ℤ)≤B := by exact_mod_cast hv
  have H := mul_le_mul hr₁ hr₂ (by positivity : 0≤(b:ℤ)) (by positivity : 0≤(A:ℤ))
  have J := mul_le_mul_of_nonneg_left (add_le_add hr₁ hr₂) (by positivity : 0≤(j:ℤ))
  unfold exterior
  linarith only [H,J]

#print axioms marginal_sound
#print axioms floorF_sound
end XILONAI.FiniteTypeC
