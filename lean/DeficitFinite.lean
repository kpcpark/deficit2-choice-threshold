import TSStrictBridge
import BipartiteChoice.Statement
namespace XILONAI.DeficitOne
open BipartiteChoice XilonGrid
set_option autoImplicit false

def sigmaQ (m : ℕ) : ℚ := 1-((m:ℚ)/(m+1:ℚ))^(m+1)

theorem finite_two_star_table :
    ∀ (s a b : Fin 23), 6≤s.val → 1≤a.val → 1≤b.val → a.val+b.val≤s.val →
        normalizedCanonical s.val < sigmaQ a.val*sigmaQ b.val := by decide +kernel

theorem finite_triangle_star_table :
    ∀ (s a : Fin 9), 6≤s.val → 1≤a.val → a.val≤s.val →
      normalizedCanonical s.val < (11/16:ℚ)*sigmaQ a.val := by decide +kernel

#print axioms finite_two_star_table
#print axioms finite_triangle_star_table
end XILONAI.DeficitOne
