import ProofLab.Erdos1011PriceN41S10A4L5Range884
import ProofLab.Erdos1011PriceN41S10A4L5Range885
import ProofLab.Erdos1011PriceN41S10A4L5Range886
import ProofLab.Erdos1011PriceN41S10A4L5Range887
import ProofLab.Erdos1011PriceN41S10A4L5Range888
import ProofLab.Erdos1011PriceN41S10A4L5Range889

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_59 {R J : Nat}
    (hR : 884 ≤ R ∧ R < 890) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 885
  · exact erdos1011PriceN41S10A4L5Range884 (by omega) hJ hsub
  ·
    by_cases h : R < 886
    · exact erdos1011PriceN41S10A4L5Range885 (by omega) hJ hsub
    ·
      by_cases h : R < 887
      · exact erdos1011PriceN41S10A4L5Range886 (by omega) hJ hsub
      ·
        by_cases h : R < 888
        · exact erdos1011PriceN41S10A4L5Range887 (by omega) hJ hsub
        ·
          by_cases h : R < 889
          · exact erdos1011PriceN41S10A4L5Range888 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range889 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_59

end ProofLab.Erdos1011N41
