import ProofLab.Erdos1011PriceN41S10A4L7Range873
import ProofLab.Erdos1011PriceN41S10A4L7Range874
import ProofLab.Erdos1011PriceN41S10A4L7Range875
import ProofLab.Erdos1011PriceN41S10A4L7Range876
import ProofLab.Erdos1011PriceN41S10A4L7Range877
import ProofLab.Erdos1011PriceN41S10A4L7Range878

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_50 {R J : Nat}
    (hR : 873 ≤ R ∧ R < 879) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 874
  · exact erdos1011PriceN41S10A4L7Range873 (by omega) hJ hsub
  ·
    by_cases h : R < 875
    · exact erdos1011PriceN41S10A4L7Range874 (by omega) hJ hsub
    ·
      by_cases h : R < 876
      · exact erdos1011PriceN41S10A4L7Range875 (by omega) hJ hsub
      ·
        by_cases h : R < 877
        · exact erdos1011PriceN41S10A4L7Range876 (by omega) hJ hsub
        ·
          by_cases h : R < 878
          · exact erdos1011PriceN41S10A4L7Range877 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range878 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_50

end ProofLab.Erdos1011N41
