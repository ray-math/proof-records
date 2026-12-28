import ProofLab.Erdos1011PriceN41S10A5L7Range968
import ProofLab.Erdos1011PriceN41S10A5L7Range970
import ProofLab.Erdos1011PriceN41S10A5L7Range971
import ProofLab.Erdos1011PriceN41S10A5L7Range972
import ProofLab.Erdos1011PriceN41S10A5L7Range973
import ProofLab.Erdos1011PriceN41S10A5L7Range974

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_63 {R J : Nat}
    (hR : 968 ≤ R ∧ R < 975) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 970
  · exact erdos1011PriceN41S10A5L7Range968 (by omega) hJ hsub
  ·
    by_cases h : R < 971
    · exact erdos1011PriceN41S10A5L7Range970 (by omega) hJ hsub
    ·
      by_cases h : R < 972
      · exact erdos1011PriceN41S10A5L7Range971 (by omega) hJ hsub
      ·
        by_cases h : R < 973
        · exact erdos1011PriceN41S10A5L7Range972 (by omega) hJ hsub
        ·
          by_cases h : R < 974
          · exact erdos1011PriceN41S10A5L7Range973 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range974 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_63

end ProofLab.Erdos1011N41
