import ProofLab.Erdos1011PriceN41S10A5L5Range935
import ProofLab.Erdos1011PriceN41S10A5L5Range936
import ProofLab.Erdos1011PriceN41S10A5L5Range937
import ProofLab.Erdos1011PriceN41S10A5L5Range938
import ProofLab.Erdos1011PriceN41S10A5L5Range939
import ProofLab.Erdos1011PriceN41S10A5L5Range940

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_65 {R J : Nat}
    (hR : 935 ≤ R ∧ R < 941) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 936
  · exact erdos1011PriceN41S10A5L5Range935 (by omega) hJ hsub
  ·
    by_cases h : R < 937
    · exact erdos1011PriceN41S10A5L5Range936 (by omega) hJ hsub
    ·
      by_cases h : R < 938
      · exact erdos1011PriceN41S10A5L5Range937 (by omega) hJ hsub
      ·
        by_cases h : R < 939
        · exact erdos1011PriceN41S10A5L5Range938 (by omega) hJ hsub
        ·
          by_cases h : R < 940
          · exact erdos1011PriceN41S10A5L5Range939 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range940 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_65

end ProofLab.Erdos1011N41
