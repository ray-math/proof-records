import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange218
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange221
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange223
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange227
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange231
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange235

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_5 {R J : Nat}
    (hR : 218 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 221
  · exact erdos1011PriceN41S10A6L7EdgeRange218 (by omega) hJ hsub
  ·
    by_cases h : R < 223
    · exact erdos1011PriceN41S10A6L7EdgeRange221 (by omega) hJ hsub
    ·
      by_cases h : R < 227
      · exact erdos1011PriceN41S10A6L7EdgeRange223 (by omega) hJ hsub
      ·
        by_cases h : R < 231
        · exact erdos1011PriceN41S10A6L7EdgeRange227 (by omega) hJ hsub
        ·
          by_cases h : R < 235
          · exact erdos1011PriceN41S10A6L7EdgeRange231 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange235 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_5

end ProofLab.Erdos1011N41
