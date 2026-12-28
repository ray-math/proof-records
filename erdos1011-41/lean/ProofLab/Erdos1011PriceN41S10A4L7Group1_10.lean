import ProofLab.Erdos1011PriceN41S10A4L7Group0_60
import ProofLab.Erdos1011PriceN41S10A4L7Group0_61
import ProofLab.Erdos1011PriceN41S10A4L7Group0_62
import ProofLab.Erdos1011PriceN41S10A4L7Group0_63
import ProofLab.Erdos1011PriceN41S10A4L7Group0_64
import ProofLab.Erdos1011PriceN41S10A4L7Group0_65

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group1_10 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 956
  · exact erdos1011PriceN41S10A4L7Group0_60 (by omega) hJ hsub
  ·
    by_cases h : R < 965
    · exact erdos1011PriceN41S10A4L7Group0_61 (by omega) hJ hsub
    ·
      by_cases h : R < 972
      · exact erdos1011PriceN41S10A4L7Group0_62 (by omega) hJ hsub
      ·
        by_cases h : R < 979
        · exact erdos1011PriceN41S10A4L7Group0_63 (by omega) hJ hsub
        ·
          by_cases h : R < 985
          · exact erdos1011PriceN41S10A4L7Group0_64 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group0_65 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group1_10

end ProofLab.Erdos1011N41
