import ProofLab.Erdos1011PriceN41S10A5L7Range953
import ProofLab.Erdos1011PriceN41S10A5L7Range954
import ProofLab.Erdos1011PriceN41S10A5L7Range955
import ProofLab.Erdos1011PriceN41S10A5L7Range956
import ProofLab.Erdos1011PriceN41S10A5L7Range957
import ProofLab.Erdos1011PriceN41S10A5L7Range958

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_61 {R J : Nat}
    (hR : 953 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 954
  · exact erdos1011PriceN41S10A5L7Range953 (by omega) hJ hsub
  ·
    by_cases h : R < 955
    · exact erdos1011PriceN41S10A5L7Range954 (by omega) hJ hsub
    ·
      by_cases h : R < 956
      · exact erdos1011PriceN41S10A5L7Range955 (by omega) hJ hsub
      ·
        by_cases h : R < 957
        · exact erdos1011PriceN41S10A5L7Range956 (by omega) hJ hsub
        ·
          by_cases h : R < 958
          · exact erdos1011PriceN41S10A5L7Range957 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range958 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_61

end ProofLab.Erdos1011N41
