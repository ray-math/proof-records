import ProofLab.Erdos1011PriceN41S10A4L7Range886
import ProofLab.Erdos1011PriceN41S10A4L7Range887
import ProofLab.Erdos1011PriceN41S10A4L7Range888
import ProofLab.Erdos1011PriceN41S10A4L7Range889
import ProofLab.Erdos1011PriceN41S10A4L7Range890
import ProofLab.Erdos1011PriceN41S10A4L7Range891

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_52 {R J : Nat}
    (hR : 886 ≤ R ∧ R < 892) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 887
  · exact erdos1011PriceN41S10A4L7Range886 (by omega) hJ hsub
  ·
    by_cases h : R < 888
    · exact erdos1011PriceN41S10A4L7Range887 (by omega) hJ hsub
    ·
      by_cases h : R < 889
      · exact erdos1011PriceN41S10A4L7Range888 (by omega) hJ hsub
      ·
        by_cases h : R < 890
        · exact erdos1011PriceN41S10A4L7Range889 (by omega) hJ hsub
        ·
          by_cases h : R < 891
          · exact erdos1011PriceN41S10A4L7Range890 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range891 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_52

end ProofLab.Erdos1011N41
