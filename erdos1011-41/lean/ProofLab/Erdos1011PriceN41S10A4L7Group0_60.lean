import ProofLab.Erdos1011PriceN41S10A4L7Range950
import ProofLab.Erdos1011PriceN41S10A4L7Range951
import ProofLab.Erdos1011PriceN41S10A4L7Range952
import ProofLab.Erdos1011PriceN41S10A4L7Range953
import ProofLab.Erdos1011PriceN41S10A4L7Range954
import ProofLab.Erdos1011PriceN41S10A4L7Range955

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_60 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 951
  · exact erdos1011PriceN41S10A4L7Range950 (by omega) hJ hsub
  ·
    by_cases h : R < 952
    · exact erdos1011PriceN41S10A4L7Range951 (by omega) hJ hsub
    ·
      by_cases h : R < 953
      · exact erdos1011PriceN41S10A4L7Range952 (by omega) hJ hsub
      ·
        by_cases h : R < 954
        · exact erdos1011PriceN41S10A4L7Range953 (by omega) hJ hsub
        ·
          by_cases h : R < 955
          · exact erdos1011PriceN41S10A4L7Range954 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range955 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_60

end ProofLab.Erdos1011N41
