import SuffixSearch
namespace XILONAI.FiniteTypeC
set_option autoImplicit false
set_option maxHeartbeats 0

def minBalanced (s r a k : ℕ) : ℕ :=
  if r=0 then a else
    ((List.range (s-a-r*k+1)).map fun d =>
      let D := d+r*k
      let q := D/r
      let t := D%r
      (a+D)*(s-q)^(r-t)*(s-q-1)^t).foldr max 0

def minStepOK (s r a k : ℕ) : Bool :=
  (List.range (s-a-(r+1)*k+1)).all fun d =>
    let x := d+k
    decide ((s-x)*minBalanced s r (a+x) k ≤ minBalanced s (r+1) a k)

theorem certified_min_table : ∀ (si : Fin 12) (ri ai ki : Fin 18),
    let s := 6+si.val
    if ri.val<s ∧ ai.val+(ri.val+1)*ki.val≤s then
      minStepOK s ri.val ai.val ki.val=true
    else True := by
  native_decide

theorem minBalanced_sound (s a k : ℕ) (l : List ℕ)
    (h₆ : 6≤s) (h₁₇ : s≤17) (hR : l.length≤s)
    (hA : a+l.sum≤s) (hk : ∀ x∈l,k≤x) :
    (a+l.sum)*(l.map (s-·)).prod ≤ minBalanced s l.length a k := by
  induction l generalizing a with
  | nil => simp [minBalanced]
  | cons x l ih =>
    have Hk : k≤x := hk x (by simp)
    have hk' : ∀ y∈l,k≤y := fun y hy => hk y (by simp [hy])
    have hm : l.length*k≤l.sum := by
      induction l with
      | nil => simp
      | cons y ys _ =>
        have H := List.sum_le_sum (l := y::ys) (f := fun _ => k) (g := id)
          (fun z hz => hk' z hz)
        simpa [List.sum_replicate, List.map_const', Nat.add_mul, Nat.add_comm] using H
    have H : a+x+l.sum≤s := by simpa [Nat.add_assoc] using hA
    have L : l.length<s := by simpa using hR
    have B : a+(l.length+1)*k≤s := by
      rw [Nat.add_mul,one_mul]
      omega
    let si : Fin 12 := ⟨s-6,by omega⟩
    let ri : Fin 18 := ⟨l.length,by omega⟩
    let ai : Fin 18 := ⟨a,by omega⟩
    let ki : Fin 18 := ⟨k,by rw [Nat.add_mul,one_mul] at B; omega⟩
    have T := certified_min_table si ri ai ki
    dsimp [si,ri,ai,ki] at T
    rw [show 6+(s-6)=s by omega,if_pos ⟨L,B⟩] at T
    have hd : x-k < s-a-(l.length+1)*k+1 := by
      rw [Nat.add_mul,one_mul]
      omega
    have t := List.all_eq_true.mp T (x-k) (List.mem_range.mpr hd)
    have e : (s-x)*minBalanced s l.length (a+x) k ≤ minBalanced s (l.length+1) a k := by
      rw [Nat.sub_add_cancel Hk] at t
      exact of_decide_eq_true t
    have hh := Nat.mul_le_mul_left (s-x) (ih (a+x) (by omega) H hk')
    simp only [List.sum_cons,List.map_cons,List.prod_cons,List.length_cons]
    calc
      _ = (s-x)*((a+x+l.sum)*(l.map (s-·)).prod) := by ring
      _ ≤ _ := hh.trans e

#print axioms minBalanced_sound
end XILONAI.FiniteTypeC
