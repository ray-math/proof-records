import ProofLab.Erdos1011PriceN41S10A4L9Range882
import ProofLab.Erdos1011PriceN41S10A4L9Range883
import ProofLab.Erdos1011PriceN41S10A4L9Range884
import ProofLab.Erdos1011PriceN41S10A4L9Range885
import ProofLab.Erdos1011PriceN41S10A4L9Range886
import ProofLab.Erdos1011PriceN41S10A4L9Range887

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_44 {R J : Nat}
    (hR : 882 ≤ R ∧ R < 888) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 883
  · exact erdos1011PriceN41S10A4L9Range882 (by omega) hJ hsub
  ·
    by_cases h : R < 884
    · exact erdos1011PriceN41S10A4L9Range883 (by omega) hJ hsub
    ·
      by_cases h : R < 885
      · exact erdos1011PriceN41S10A4L9Range884 (by omega) hJ hsub
      ·
        by_cases h : R < 886
        · exact erdos1011PriceN41S10A4L9Range885 (by omega) hJ hsub
        ·
          by_cases h : R < 887
          · exact erdos1011PriceN41S10A4L9Range886 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range887 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_44

end ProofLab.Erdos1011N41
