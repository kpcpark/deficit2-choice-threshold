import FiniteWeightFormula

namespace XILONAI.FiniteTypeC

theorem PA_perm (s : ℕ) {l r : List Row} (h : l.Perm r) : PA s l=PA s r :=
  (h.map _).prod_eq
theorem PD_perm (s : ℕ) {l r : List Row} (h : l.Perm r) : PD s l=PD s r :=
  (h.map _).prod_eq
theorem N_perm (s : ℕ) {l r : List Row} (h : l.Perm r) : N s l=N s r :=
  (h.map _).prod_eq
theorem U_perm {l r : List Row} (h : l.Perm r) : U l=U r :=
  (h.map _).sum_eq
theorem V_perm {l r : List Row} (h : l.Perm r) : V l=V r :=
  (h.map _).sum_eq

theorem E_perm (s : ℕ) {l r : List Row} (h : l.Perm r) : E s l=E s r := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [E,ih,N_perm s h]
  | swap x y l => simp only [E,N_cons]; ring
  | trans p q hp hq => exact hp.trans hq

theorem score_perm (s j : ℕ) {l r : List Row} (h : l.Perm r) :
    scaledScore s j l=scaledScore s j r := by
  simp only [scaledScore,h.length_eq,U_perm h,V_perm h,PA_perm s h,PD_perm s h,N_perm s h,E_perm s h]

def Row.swap (r : Row) : Row := ⟨r.v,r.u,r.g⟩

theorem row_swap_valid (s : ℕ) (r : Row) : r.swap.Valid s ↔ r.Valid s := by
  simp only [Row.Valid,Row.swap]
  omega

@[simp] theorem U_swap (l : List Row) : U (l.map Row.swap)=V l := by
  simp [U,V,List.map_map,Function.comp_def,Row.swap]
@[simp] theorem V_swap (l : List Row) : V (l.map Row.swap)=U l := by
  simp [U,V,List.map_map,Function.comp_def,Row.swap]
@[simp] theorem PA_swap (s : ℕ) (l : List Row) : PA s (l.map Row.swap)=PD s l := by
  simp [PA,PD,product,List.map_map,Function.comp_def,Row.swap]
@[simp] theorem PD_swap (s : ℕ) (l : List Row) : PD s (l.map Row.swap)=PA s l := by
  simp [PA,PD,product,List.map_map,Function.comp_def,Row.swap]
@[simp] theorem N_swap (s : ℕ) (l : List Row) : N s (l.map Row.swap)=N s l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.map_cons,N_cons,ih]
    simp [Row.rho,Row.swap,add_comm]
@[simp] theorem E_swap (s : ℕ) (l : List Row) : E s (l.map Row.swap)=E s l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp [E,ih,Row.rho,Row.pair,Row.swap,add_comm,mul_comm]

theorem score_swap (s j : ℕ) (l : List Row) : scaledScore s j (l.map Row.swap)=scaledScore s j l := by
  simp only [scaledScore,List.length_map,U_swap,V_swap,PA_swap,PD_swap,N_swap,E_swap,exterior]
  ring

#print axioms score_swap
#print axioms score_perm
end XILONAI.FiniteTypeC
