import ProofLab.Erdos1011PriceN41S10A5L7Range918
import ProofLab.Erdos1011PriceN41S10A5L7Range919
import ProofLab.Erdos1011PriceN41S10A5L7Range920
import ProofLab.Erdos1011PriceN41S10A5L7Range922
import ProofLab.Erdos1011PriceN41S10A5L7Range923
import ProofLab.Erdos1011PriceN41S10A5L7Range924

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_56 {R J : Nat}
    (hR : 918 ≤ R ∧ R < 925) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 919
  · exact erdos1011PriceN41S10A5L7Range918 (by omega) hJ hsub
  ·
    by_cases h : R < 920
    · exact erdos1011PriceN41S10A5L7Range919 (by omega) hJ hsub
    ·
      by_cases h : R < 922
      · exact erdos1011PriceN41S10A5L7Range920 (by omega) hJ hsub
      ·
        by_cases h : R < 923
        · exact erdos1011PriceN41S10A5L7Range922 (by omega) hJ hsub
        ·
          by_cases h : R < 924
          · exact erdos1011PriceN41S10A5L7Range923 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range924 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_56

end ProofLab.Erdos1011N41
