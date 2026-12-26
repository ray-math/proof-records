import ProofLab.Erdos1011PriceS10A6L7EdgeRange253
import ProofLab.Erdos1011PriceS10A6L7EdgeRange254
import ProofLab.Erdos1011PriceS10A6L7EdgeRange255
import ProofLab.Erdos1011PriceS10A6L7EdgeRange262
import ProofLab.Erdos1011PriceS10A6L7EdgeRange271
import ProofLab.Erdos1011PriceS10A6L7EdgeRange279

theorem erdos1011PriceS10A6L7EdgeGroup0_7 {R J : Nat}
    (hR : 253 ≤ R ∧ R < 285) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  by_cases h : R < 254
  · exact erdos1011PriceS10A6L7EdgeRange253 (by omega) hJ hsub
  ·
    by_cases h : R < 255
    · exact erdos1011PriceS10A6L7EdgeRange254 (by omega) hJ hsub
    ·
      by_cases h : R < 262
      · exact erdos1011PriceS10A6L7EdgeRange255 (by omega) hJ hsub
      ·
        by_cases h : R < 271
        · exact erdos1011PriceS10A6L7EdgeRange262 (by omega) hJ hsub
        ·
          by_cases h : R < 279
          · exact erdos1011PriceS10A6L7EdgeRange271 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L7EdgeRange279 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L7EdgeGroup0_7
