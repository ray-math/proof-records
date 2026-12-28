import ProofLab.Erdos1011PriceN41S10A4L7Range121
import ProofLab.Erdos1011PriceN41S10A4L7Range126
import ProofLab.Erdos1011PriceN41S10A4L7Range135
import ProofLab.Erdos1011PriceN41S10A4L7Range145
import ProofLab.Erdos1011PriceN41S10A4L7Range152
import ProofLab.Erdos1011PriceN41S10A4L7Range158

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_2 {R J : Nat}
    (hR : 121 ≤ R ∧ R < 165) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 126
  · exact erdos1011PriceN41S10A4L7Range121 (by omega) hJ hsub
  ·
    by_cases h : R < 135
    · exact erdos1011PriceN41S10A4L7Range126 (by omega) hJ hsub
    ·
      by_cases h : R < 145
      · exact erdos1011PriceN41S10A4L7Range135 (by omega) hJ hsub
      ·
        by_cases h : R < 152
        · exact erdos1011PriceN41S10A4L7Range145 (by omega) hJ hsub
        ·
          by_cases h : R < 158
          · exact erdos1011PriceN41S10A4L7Range152 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range158 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_2

end ProofLab.Erdos1011N41
