import FiniteTChoiceCoverage
namespace XILONAI.FiniteT
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Recover exactly the arrays attached to the finite search from an arbitrary
nonnegative 13-atom profile with the three full triangle rows. -/
theorem atom_profile_mem (s : ℕ) (u : ℕ → ℕ)
    (h0 : u 1+u 3+u 5+u 9+u 11+u 13=s)
    (h1 : u 2+u 3+u 6+u 10+u 11+u 14=s)
    (h2 : u 4+u 5+u 6+u 12+u 13+u 14=s)
    (h3 : u 8+u 9+u 10+u 11+u 12+u 13+u 14≤s) :
    let a := u 3+u 11
    let b := u 5+u 13
    let c := u 6+u 14
    let x := triangleCoeffs s a b c
    let z := #[0,u 1,u 2,u 3,u 4,u 5,u 6,0,u 8,u 9,u 10,u 11,u 12,u 13,u 14,0]
    let d := s-(u 8+u 9+u 10+u 11+u 12+u 13+u 14)
    a+b≤s ∧ a+c≤s ∧ b+c≤s ∧
      (d,z)∈choices s x triangleMasks 0 (Array.replicate 16 0) := by
  dsimp only
  refine ⟨by omega,by omega,by omega,?_⟩
  let x := triangleCoeffs s (u 3+u 11) (u 5+u 13) (u 6+u 14)
  have E1 : s-(u 3+u 11)-(u 5+u 13)=u 1+u 9 := by omega
  have E2 : s-(u 3+u 11)-(u 6+u 14)=u 2+u 10 := by omega
  have E4 : s-(u 5+u 13)-(u 6+u 14)=u 4+u 12 := by omega
  let f : ℕ → ℕ := fun k => u (if k=8 then 8 else k+8)
  have H := reconstruct_mem s x f triangleMasks 0 (Array.replicate 16 0)
  have hf : ∀ k∈triangleMasks, f k≤x[k]?.getD 0 := by
    intro k hk
    simp [triangleMasks] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [x,f,triangleCoeffs,E1,E2,E4]
  have hb : 0+(triangleMasks.map f).sum+f 8≤s := by
    simp [triangleMasks,f]
    omega
  have H' := H hf hb
  have Eq : reconstruct s x f triangleMasks 0 (Array.replicate 16 0) =
      (s-(u 8+u 9+u 10+u 11+u 12+u 13+u 14),
        #[0,u 1,u 2,u 3,u 4,u 5,u 6,0,u 8,u 9,u 10,u 11,u 12,u 13,u 14,0]) := by
    apply Prod.ext
    · rw [reconstruct_remaining]
      simp [triangleMasks,f]
      omega
    · have h1' : x[1]?.getD 0 - f 1 = u 1 := by simp [x,f,triangleCoeffs,E1]
      have h2' : x[2]?.getD 0 - f 2 = u 2 := by simp [x,f,triangleCoeffs,E2]
      have h3' : x[3]?.getD 0 - f 3 = u 3 := by simp [x,f,triangleCoeffs]
      have h4' : x[4]?.getD 0 - f 4 = u 4 := by simp [x,f,triangleCoeffs,E4]
      have h5' : x[5]?.getD 0 - f 5 = u 5 := by simp [x,f,triangleCoeffs]
      have h6' : x[6]?.getD 0 - f 6 = u 6 := by simp [x,f,triangleCoeffs]
      simp only [triangleMasks,reconstruct,h1',h2',h3',h4',h5',h6']
      apply Array.toList_inj.mp
      simp only [Array.toList_set!,Array.toList_replicate]
      rfl
  rw [Eq] at H'
  exact H'

#print axioms atom_profile_mem
end XILONAI.FiniteT
