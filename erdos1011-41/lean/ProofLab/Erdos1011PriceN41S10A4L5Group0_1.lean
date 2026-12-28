import ProofLab.Erdos1011PriceN41S10A4L5Range73
import ProofLab.Erdos1011PriceN41S10A4L5Range83
import ProofLab.Erdos1011PriceN41S10A4L5Range91
import ProofLab.Erdos1011PriceN41S10A4L5Range97
import ProofLab.Erdos1011PriceN41S10A4L5Range104
import ProofLab.Erdos1011PriceN41S10A4L5Range109

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_1 {R J : Nat}
    (hR : 73 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 83
  · exact erdos1011PriceN41S10A4L5Range73 (by omega) hJ hsub
  ·
    by_cases h : R < 91
    · exact erdos1011PriceN41S10A4L5Range83 (by omega) hJ hsub
    ·
      by_cases h : R < 97
      · exact erdos1011PriceN41S10A4L5Range91 (by omega) hJ hsub
      ·
        by_cases h : R < 104
        · exact erdos1011PriceN41S10A4L5Range97 (by omega) hJ hsub
        ·
          by_cases h : R < 109
          · exact erdos1011PriceN41S10A4L5Range104 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range109 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_1

end ProofLab.Erdos1011N41
