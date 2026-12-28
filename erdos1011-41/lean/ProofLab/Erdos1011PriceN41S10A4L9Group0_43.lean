import ProofLab.Erdos1011PriceN41S10A4L9Range875
import ProofLab.Erdos1011PriceN41S10A4L9Range876
import ProofLab.Erdos1011PriceN41S10A4L9Range877
import ProofLab.Erdos1011PriceN41S10A4L9Range878
import ProofLab.Erdos1011PriceN41S10A4L9Range879
import ProofLab.Erdos1011PriceN41S10A4L9Range880

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_43 {R J : Nat}
    (hR : 875 ≤ R ∧ R < 882) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 876
  · exact erdos1011PriceN41S10A4L9Range875 (by omega) hJ hsub
  ·
    by_cases h : R < 877
    · exact erdos1011PriceN41S10A4L9Range876 (by omega) hJ hsub
    ·
      by_cases h : R < 878
      · exact erdos1011PriceN41S10A4L9Range877 (by omega) hJ hsub
      ·
        by_cases h : R < 879
        · exact erdos1011PriceN41S10A4L9Range878 (by omega) hJ hsub
        ·
          by_cases h : R < 880
          · exact erdos1011PriceN41S10A4L9Range879 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range880 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_43

end ProofLab.Erdos1011N41
