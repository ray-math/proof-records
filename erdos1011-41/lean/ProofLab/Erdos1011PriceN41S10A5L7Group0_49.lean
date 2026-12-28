import ProofLab.Erdos1011PriceN41S10A5L7Range859
import ProofLab.Erdos1011PriceN41S10A5L7Range860
import ProofLab.Erdos1011PriceN41S10A5L7Range861
import ProofLab.Erdos1011PriceN41S10A5L7Range862
import ProofLab.Erdos1011PriceN41S10A5L7Range863
import ProofLab.Erdos1011PriceN41S10A5L7Range864

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_49 {R J : Nat}
    (hR : 859 ≤ R ∧ R < 867) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 860
  · exact erdos1011PriceN41S10A5L7Range859 (by omega) hJ hsub
  ·
    by_cases h : R < 861
    · exact erdos1011PriceN41S10A5L7Range860 (by omega) hJ hsub
    ·
      by_cases h : R < 862
      · exact erdos1011PriceN41S10A5L7Range861 (by omega) hJ hsub
      ·
        by_cases h : R < 863
        · exact erdos1011PriceN41S10A5L7Range862 (by omega) hJ hsub
        ·
          by_cases h : R < 864
          · exact erdos1011PriceN41S10A5L7Range863 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range864 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_49

end ProofLab.Erdos1011N41
