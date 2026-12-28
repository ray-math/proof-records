import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange113
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange117
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange120
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange123
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange125
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange127

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_2 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 117
  · exact erdos1011PriceN41S10A7L5EdgeRange113 (by omega) hJ hsub
  ·
    by_cases h : R < 120
    · exact erdos1011PriceN41S10A7L5EdgeRange117 (by omega) hJ hsub
    ·
      by_cases h : R < 123
      · exact erdos1011PriceN41S10A7L5EdgeRange120 (by omega) hJ hsub
      ·
        by_cases h : R < 125
        · exact erdos1011PriceN41S10A7L5EdgeRange123 (by omega) hJ hsub
        ·
          by_cases h : R < 127
          · exact erdos1011PriceN41S10A7L5EdgeRange125 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange127 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_2

end ProofLab.Erdos1011N41
