import ProofLab.Erdos1011PriceN41S10A5L7Range934
import ProofLab.Erdos1011PriceN41S10A5L7Range935
import ProofLab.Erdos1011PriceN41S10A5L7Range936
import ProofLab.Erdos1011PriceN41S10A5L7Range937
import ProofLab.Erdos1011PriceN41S10A5L7Range938
import ProofLab.Erdos1011PriceN41S10A5L7Range939

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_58 {R J : Nat}
    (hR : 934 ≤ R ∧ R < 940) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 935
  · exact erdos1011PriceN41S10A5L7Range934 (by omega) hJ hsub
  ·
    by_cases h : R < 936
    · exact erdos1011PriceN41S10A5L7Range935 (by omega) hJ hsub
    ·
      by_cases h : R < 937
      · exact erdos1011PriceN41S10A5L7Range936 (by omega) hJ hsub
      ·
        by_cases h : R < 938
        · exact erdos1011PriceN41S10A5L7Range937 (by omega) hJ hsub
        ·
          by_cases h : R < 939
          · exact erdos1011PriceN41S10A5L7Range938 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range939 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_58

end ProofLab.Erdos1011N41
