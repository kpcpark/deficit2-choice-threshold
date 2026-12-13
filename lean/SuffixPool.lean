import ForcedSearch
namespace XILONAI.FiniteTypeC
set_option autoImplicit false

def after (p : List Row) (pool : List Row) : List Row :=
  match p with
  | [] => pool
  | x::_ => pool.dropWhile (fun y => !(decide (rowLE x y)))

theorem mem_dropWhile_true {α : Type} (f : α → Bool) (x : α) (l : List α)
    (h : x ∈ l) (hf : f x=false) : x ∈ l.dropWhile f := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.dropWhile]
    cases he : f y
    · simpa only [he,Bool.false_eq_true,if_false] using h
    · simp only [he,if_true]
      rcases List.mem_cons.mp h with rfl | hh
      · simp_all
      · exact ih hh

theorem mem_after (p : List Row) (x : Row) (pool : List Row)
    (h : x ∈ pool) (horder : p.head?.all (fun y => decide (rowLE y x))=true) :
    x ∈ after p pool := by
  cases p with
  | nil => exact h
  | cons y p =>
    apply mem_dropWhile_true _ _ _ h
    simpa [Option.all] using horder

end XILONAI.FiniteTypeC
