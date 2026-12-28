import ProofLab.Erdos1011PriceN41S9A4L9Group1_0
import ProofLab.Erdos1011PriceN41S9A4L9Group1_1
import ProofLab.Erdos1011PriceN41S9A4L9Group1_2
import ProofLab.Erdos1011PriceN41S9A4L9Group1_3

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S9A4L9Group2_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S9A4L9Bad) := by
  by_cases h : R < 238
  · exact erdos1011PriceN41S9A4L9Group1_0 (by omega) hJ hsub
  ·
    by_cases h : R < 389
    · exact erdos1011PriceN41S9A4L9Group1_1 (by omega) hJ hsub
    ·
      by_cases h : R < 503
      · exact erdos1011PriceN41S9A4L9Group1_2 (by omega) hJ hsub
      ·
        exact erdos1011PriceN41S9A4L9Group1_3 (by omega) hJ hsub

#print axioms erdos1011PriceN41S9A4L9Group2_0

end ProofLab.Erdos1011N41
