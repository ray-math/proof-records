import ProofLab.Erdos1011PriceN41S10A5L5Range890
import ProofLab.Erdos1011PriceN41S10A5L5Range891
import ProofLab.Erdos1011PriceN41S10A5L5Range892
import ProofLab.Erdos1011PriceN41S10A5L5Range893
import ProofLab.Erdos1011PriceN41S10A5L5Range894
import ProofLab.Erdos1011PriceN41S10A5L5Range895

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_60 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 891
  · exact erdos1011PriceN41S10A5L5Range890 (by omega) hJ hsub
  ·
    by_cases h : R < 892
    · exact erdos1011PriceN41S10A5L5Range891 (by omega) hJ hsub
    ·
      by_cases h : R < 893
      · exact erdos1011PriceN41S10A5L5Range892 (by omega) hJ hsub
      ·
        by_cases h : R < 894
        · exact erdos1011PriceN41S10A5L5Range893 (by omega) hJ hsub
        ·
          by_cases h : R < 895
          · exact erdos1011PriceN41S10A5L5Range894 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range895 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_60

end ProofLab.Erdos1011N41
