import ProofLab.Erdos1011PriceN41S10A5L7Range889
import ProofLab.Erdos1011PriceN41S10A5L7Range890
import ProofLab.Erdos1011PriceN41S10A5L7Range891
import ProofLab.Erdos1011PriceN41S10A5L7Range892
import ProofLab.Erdos1011PriceN41S10A5L7Range893
import ProofLab.Erdos1011PriceN41S10A5L7Range894

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_53 {R J : Nat}
    (hR : 889 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 890
  · exact erdos1011PriceN41S10A5L7Range889 (by omega) hJ hsub
  ·
    by_cases h : R < 891
    · exact erdos1011PriceN41S10A5L7Range890 (by omega) hJ hsub
    ·
      by_cases h : R < 892
      · exact erdos1011PriceN41S10A5L7Range891 (by omega) hJ hsub
      ·
        by_cases h : R < 893
        · exact erdos1011PriceN41S10A5L7Range892 (by omega) hJ hsub
        ·
          by_cases h : R < 894
          · exact erdos1011PriceN41S10A5L7Range893 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range894 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_53

end ProofLab.Erdos1011N41
