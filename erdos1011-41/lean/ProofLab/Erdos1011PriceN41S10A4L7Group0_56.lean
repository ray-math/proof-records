import ProofLab.Erdos1011PriceN41S10A4L7Range922
import ProofLab.Erdos1011PriceN41S10A4L7Range923
import ProofLab.Erdos1011PriceN41S10A4L7Range924
import ProofLab.Erdos1011PriceN41S10A4L7Range925
import ProofLab.Erdos1011PriceN41S10A4L7Range926
import ProofLab.Erdos1011PriceN41S10A4L7Range927

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_56 {R J : Nat}
    (hR : 922 ≤ R ∧ R < 928) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 923
  · exact erdos1011PriceN41S10A4L7Range922 (by omega) hJ hsub
  ·
    by_cases h : R < 924
    · exact erdos1011PriceN41S10A4L7Range923 (by omega) hJ hsub
    ·
      by_cases h : R < 925
      · exact erdos1011PriceN41S10A4L7Range924 (by omega) hJ hsub
      ·
        by_cases h : R < 926
        · exact erdos1011PriceN41S10A4L7Range925 (by omega) hJ hsub
        ·
          by_cases h : R < 927
          · exact erdos1011PriceN41S10A4L7Range926 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range927 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_56

end ProofLab.Erdos1011N41
