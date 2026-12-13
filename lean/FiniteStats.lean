import TypeCAbove18

namespace XILONAI.FiniteTypeC

structure Row where
  u : ℕ
  v : ℕ
  g : ℕ
  deriving DecidableEq, Repr

def Row.rho (s : ℕ) (r : Row) := s - (r.u+r.v-r.g)
def Row.pair (r : Row) := (r.u-r.g)*(r.v-r.g)
def Row.Valid (s : ℕ) (r : Row) : Prop :=
  r.g≤r.u ∧ r.g≤r.v ∧ r.u+r.v-r.g≤s

def U (r : List Row) := (r.map Row.u).sum
def V (r : List Row) := (r.map Row.v).sum
def product (s : ℕ) (f : Row → ℕ) (l : List Row) := (l.map (fun r => s-f r)).prod
def PA (s : ℕ) (l : List Row) := product s Row.u l
def PD (s : ℕ) (l : List Row) := product s Row.v l
def N (s : ℕ) (l : List Row) := (l.map (Row.rho s)).prod
def E (s : ℕ) : List Row → ℕ
  | [] => 0
  | r::l => r.pair * N s l + r.rho s * E s l

@[simp] theorem U_app (p l : List Row) : U (p++l)=U p+U l := by simp [U]
@[simp] theorem V_app (p l : List Row) : V (p++l)=V p+V l := by simp [V]
@[simp] theorem PA_app (s : ℕ) (p l : List Row) : PA s (p++l)= PA s p*PA s l := by simp [PA,product]
@[simp] theorem PD_app (s : ℕ) (p l : List Row) : PD s (p++l)= PD s p*PD s l := by simp [PD,product]
@[simp] theorem N_app (s : ℕ) (p l : List Row) : N s (p++l)= N s p*N s l := by simp [N]
@[simp] theorem N_cons (s : ℕ) (r : Row) (l : List Row) : N s (r::l)=r.rho s*N s l := rfl
@[simp] theorem N_nil (s : ℕ) : N s []=1 := rfl

theorem E_app (s : ℕ) (p l : List Row) :
    E s (p++l)=E s p*N s l+N s p*E s l := by
  induction p with
  | nil => simp [E]
  | cons r p ih =>
    simp only [List.cons_append,E,ih,N_app,N_cons]
    ring

theorem N_upper (s : ℕ) (l : List Row) : N s l≤s^l.length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [N_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le ..) ih

theorem N_deficit (s : ℕ) (l : List Row) :
    s^l.length ≤ N s l+s^(l.length-1)*(U l+V l) := by
  induction l with
  | nil => simp [U,V]
  | cons r l ih =>
    cases l with
    | nil =>
      simp only [List.length_cons,List.length_nil,N_cons,N_nil,Nat.zero_add,pow_one,Nat.sub_self,pow_zero,
        mul_one,one_mul]
      simp only [U,V,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      unfold Row.rho
      omega
    | cons h t =>
      let q := h::t
      change s^(q.length+1) ≤ r.rho s*N s q+s^(q.length+1-1)*
        ((r.u+U q)+(r.v+V q))
      have hh : s^q.length ≤ N s q+s^(q.length-1)*(U q+V q) := ih
      have hh' := Nat.mul_le_mul_right s hh
      have Hs : q.length-1+1=q.length := by simp [q]
      have hcap : N s q≤s^q.length := N_upper s q
      have hp : s≤r.rho s+(r.u+r.v) := by unfold Row.rho; omega
      rw [Nat.add_mul, Nat.mul_assoc] at hh'
      have hfoo : (s^(q.length-1)*(U q+V q))*s=s^q.length*(U q+V q) := by
        rw [show (s^(q.length-1)*(U q+V q))*s =
          (s^(q.length-1)*s)*(U q+V q) by ring,←pow_succ,Hs]
      have hh2 : s^(q.length+1)≤N s q*s+s^q.length*(U q+V q) := by
        rw [pow_succ]
        calc
          _ ≤ (N s q+s^(q.length-1)*(U q+V q))*s := Nat.mul_le_mul_right _ hh
          _ = _ := by rw [Nat.add_mul,hfoo]
      have H := Nat.mul_le_mul_left (N s q) hp
      have Q := Nat.mul_le_mul_right (r.u+r.v) hcap
      rw [Nat.mul_add] at H
      simp only [Nat.add_sub_cancel]
      nlinarith only [hh2,H,Q]

theorem N_tail_lower (s a b : ℕ) (l : List Row) (hn : 0<l.length)
    (hU : a+U l≤s) (hV : b+V l≤s) :
    s^(l.length-1)*(a+b-s) ≤ N s l := by
  by_cases H : a+b≤s
  · simp [Nat.sub_eq_zero_of_le H]
  · have hh : a+b-s+(U l+V l)≤s := by omega
    have H' := Nat.mul_le_mul_left (s^(l.length-1)) hh
    rw [Nat.mul_add,←pow_succ,show l.length-1+1=l.length by omega] at H'
    have HD := N_deficit s l
    omega

#print axioms E_app
#print axioms N_tail_lower
end XILONAI.FiniteTypeC
