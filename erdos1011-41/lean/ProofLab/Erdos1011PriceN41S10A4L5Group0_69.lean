import ProofLab.Erdos1011PriceN41S10A4L5Range960
import ProofLab.Erdos1011PriceN41S10A4L5Range963
import ProofLab.Erdos1011PriceN41S10A4L5Range965
import ProofLab.Erdos1011PriceN41S10A4L5Range966
import ProofLab.Erdos1011PriceN41S10A4L5Range967
import ProofLab.Erdos1011PriceN41S10A4L5Range968

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_69 {R J : Nat}
    (hR : 960 ≤ R ∧ R < 969) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 963
  · exact erdos1011PriceN41S10A4L5Range960 (by omega) hJ hsub
  ·
    by_cases h : R < 965
    · exact erdos1011PriceN41S10A4L5Range963 (by omega) hJ hsub
    ·
      by_cases h : R < 966
      · exact erdos1011PriceN41S10A4L5Range965 (by omega) hJ hsub
      ·
        by_cases h : R < 967
        · exact erdos1011PriceN41S10A4L5Range966 (by omega) hJ hsub
        ·
          by_cases h : R < 968
          · exact erdos1011PriceN41S10A4L5Range967 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range968 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_69

end ProofLab.Erdos1011N41
