import ProofLab.Erdos1011PriceN41S10A4L7Range165
import ProofLab.Erdos1011PriceN41S10A4L7Range170
import ProofLab.Erdos1011PriceN41S10A4L7Range174
import ProofLab.Erdos1011PriceN41S10A4L7Range179
import ProofLab.Erdos1011PriceN41S10A4L7Range183
import ProofLab.Erdos1011PriceN41S10A4L7Range187

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_3 {R J : Nat}
    (hR : 165 ≤ R ∧ R < 190) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 170
  · exact erdos1011PriceN41S10A4L7Range165 (by omega) hJ hsub
  ·
    by_cases h : R < 174
    · exact erdos1011PriceN41S10A4L7Range170 (by omega) hJ hsub
    ·
      by_cases h : R < 179
      · exact erdos1011PriceN41S10A4L7Range174 (by omega) hJ hsub
      ·
        by_cases h : R < 183
        · exact erdos1011PriceN41S10A4L7Range179 (by omega) hJ hsub
        ·
          by_cases h : R < 187
          · exact erdos1011PriceN41S10A4L7Range183 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range187 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_3

end ProofLab.Erdos1011N41
