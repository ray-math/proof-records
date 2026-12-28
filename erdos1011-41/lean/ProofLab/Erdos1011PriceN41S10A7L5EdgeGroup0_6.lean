import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange220
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange222
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange224
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange229
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange231
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange233

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_6 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 222
  · exact erdos1011PriceN41S10A7L5EdgeRange220 (by omega) hJ hsub
  ·
    by_cases h : R < 224
    · exact erdos1011PriceN41S10A7L5EdgeRange222 (by omega) hJ hsub
    ·
      by_cases h : R < 229
      · exact erdos1011PriceN41S10A7L5EdgeRange224 (by omega) hJ hsub
      ·
        by_cases h : R < 231
        · exact erdos1011PriceN41S10A7L5EdgeRange229 (by omega) hJ hsub
        ·
          by_cases h : R < 233
          · exact erdos1011PriceN41S10A7L5EdgeRange231 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange233 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_6

end ProofLab.Erdos1011N41
