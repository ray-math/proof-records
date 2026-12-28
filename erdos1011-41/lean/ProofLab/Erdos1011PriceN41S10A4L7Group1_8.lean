import ProofLab.Erdos1011PriceN41S10A4L7Group0_48
import ProofLab.Erdos1011PriceN41S10A4L7Group0_49
import ProofLab.Erdos1011PriceN41S10A4L7Group0_50
import ProofLab.Erdos1011PriceN41S10A4L7Group0_51
import ProofLab.Erdos1011PriceN41S10A4L7Group0_52
import ProofLab.Erdos1011PriceN41S10A4L7Group0_53

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group1_8 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 903) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 862
  · exact erdos1011PriceN41S10A4L7Group0_48 (by omega) hJ hsub
  ·
    by_cases h : R < 873
    · exact erdos1011PriceN41S10A4L7Group0_49 (by omega) hJ hsub
    ·
      by_cases h : R < 879
      · exact erdos1011PriceN41S10A4L7Group0_50 (by omega) hJ hsub
      ·
        by_cases h : R < 886
        · exact erdos1011PriceN41S10A4L7Group0_51 (by omega) hJ hsub
        ·
          by_cases h : R < 892
          · exact erdos1011PriceN41S10A4L7Group0_52 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group0_53 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group1_8

end ProofLab.Erdos1011N41
