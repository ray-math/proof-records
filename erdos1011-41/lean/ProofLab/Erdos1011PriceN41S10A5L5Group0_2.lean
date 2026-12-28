import ProofLab.Erdos1011PriceN41S10A5L5Range113
import ProofLab.Erdos1011PriceN41S10A5L5Range117
import ProofLab.Erdos1011PriceN41S10A5L5Range120
import ProofLab.Erdos1011PriceN41S10A5L5Range123
import ProofLab.Erdos1011PriceN41S10A5L5Range125
import ProofLab.Erdos1011PriceN41S10A5L5Range127

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_2 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 117
  · exact erdos1011PriceN41S10A5L5Range113 (by omega) hJ hsub
  ·
    by_cases h : R < 120
    · exact erdos1011PriceN41S10A5L5Range117 (by omega) hJ hsub
    ·
      by_cases h : R < 123
      · exact erdos1011PriceN41S10A5L5Range120 (by omega) hJ hsub
      ·
        by_cases h : R < 125
        · exact erdos1011PriceN41S10A5L5Range123 (by omega) hJ hsub
        ·
          by_cases h : R < 127
          · exact erdos1011PriceN41S10A5L5Range125 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range127 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_2

end ProofLab.Erdos1011N41
