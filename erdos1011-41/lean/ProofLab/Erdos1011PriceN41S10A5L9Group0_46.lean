import ProofLab.Erdos1011PriceN41S10A5L9Range892
import ProofLab.Erdos1011PriceN41S10A5L9Range893
import ProofLab.Erdos1011PriceN41S10A5L9Range894
import ProofLab.Erdos1011PriceN41S10A5L9Range895
import ProofLab.Erdos1011PriceN41S10A5L9Range896
import ProofLab.Erdos1011PriceN41S10A5L9Range902

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_46 {R J : Nat}
    (hR : 892 ≤ R ∧ R < 906) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 893
  · exact erdos1011PriceN41S10A5L9Range892 (by omega) hJ hsub
  ·
    by_cases h : R < 894
    · exact erdos1011PriceN41S10A5L9Range893 (by omega) hJ hsub
    ·
      by_cases h : R < 895
      · exact erdos1011PriceN41S10A5L9Range894 (by omega) hJ hsub
      ·
        by_cases h : R < 896
        · exact erdos1011PriceN41S10A5L9Range895 (by omega) hJ hsub
        ·
          by_cases h : R < 902
          · exact erdos1011PriceN41S10A5L9Range896 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range902 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_46

end ProofLab.Erdos1011N41
