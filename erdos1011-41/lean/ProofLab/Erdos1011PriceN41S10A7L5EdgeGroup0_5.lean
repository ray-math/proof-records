import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange197
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange202
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange206
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange210
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange214
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange217

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_5 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 202
  · exact erdos1011PriceN41S10A7L5EdgeRange197 (by omega) hJ hsub
  ·
    by_cases h : R < 206
    · exact erdos1011PriceN41S10A7L5EdgeRange202 (by omega) hJ hsub
    ·
      by_cases h : R < 210
      · exact erdos1011PriceN41S10A7L5EdgeRange206 (by omega) hJ hsub
      ·
        by_cases h : R < 214
        · exact erdos1011PriceN41S10A7L5EdgeRange210 (by omega) hJ hsub
        ·
          by_cases h : R < 217
          · exact erdos1011PriceN41S10A7L5EdgeRange214 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange217 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_5

end ProofLab.Erdos1011N41
