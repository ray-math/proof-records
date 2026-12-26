import ProofLab.Erdos1011PriceS8L5Range252
import ProofLab.Erdos1011PriceS8L5Range253
import ProofLab.Erdos1011PriceS8L5Range254
import ProofLab.Erdos1011PriceS8L5Range255

theorem erdos1011PriceS8L5Group0_9 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  by_cases h : R < 253
  · exact erdos1011PriceS8L5Range252 (by omega) hJ hsub
  ·
    by_cases h : R < 254
    · exact erdos1011PriceS8L5Range253 (by omega) hJ hsub
    ·
      by_cases h : R < 255
      · exact erdos1011PriceS8L5Range254 (by omega) hJ hsub
      ·
        exact erdos1011PriceS8L5Range255 (by omega) hJ hsub

#print axioms erdos1011PriceS8L5Group0_9
