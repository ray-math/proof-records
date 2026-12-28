import ProofLab.Erdos1011PriceN41S10A4L7Range965
import ProofLab.Erdos1011PriceN41S10A4L7Range966
import ProofLab.Erdos1011PriceN41S10A4L7Range967
import ProofLab.Erdos1011PriceN41S10A4L7Range968
import ProofLab.Erdos1011PriceN41S10A4L7Range970
import ProofLab.Erdos1011PriceN41S10A4L7Range971

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_62 {R J : Nat}
    (hR : 965 ≤ R ∧ R < 972) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 966
  · exact erdos1011PriceN41S10A4L7Range965 (by omega) hJ hsub
  ·
    by_cases h : R < 967
    · exact erdos1011PriceN41S10A4L7Range966 (by omega) hJ hsub
    ·
      by_cases h : R < 968
      · exact erdos1011PriceN41S10A4L7Range967 (by omega) hJ hsub
      ·
        by_cases h : R < 970
        · exact erdos1011PriceN41S10A4L7Range968 (by omega) hJ hsub
        ·
          by_cases h : R < 971
          · exact erdos1011PriceN41S10A4L7Range970 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range971 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_62

end ProofLab.Erdos1011N41
