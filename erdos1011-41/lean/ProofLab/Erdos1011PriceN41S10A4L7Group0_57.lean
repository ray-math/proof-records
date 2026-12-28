import ProofLab.Erdos1011PriceN41S10A4L7Range928
import ProofLab.Erdos1011PriceN41S10A4L7Range931
import ProofLab.Erdos1011PriceN41S10A4L7Range933
import ProofLab.Erdos1011PriceN41S10A4L7Range934
import ProofLab.Erdos1011PriceN41S10A4L7Range935
import ProofLab.Erdos1011PriceN41S10A4L7Range936

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_57 {R J : Nat}
    (hR : 928 ≤ R ∧ R < 937) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 931
  · exact erdos1011PriceN41S10A4L7Range928 (by omega) hJ hsub
  ·
    by_cases h : R < 933
    · exact erdos1011PriceN41S10A4L7Range931 (by omega) hJ hsub
    ·
      by_cases h : R < 934
      · exact erdos1011PriceN41S10A4L7Range933 (by omega) hJ hsub
      ·
        by_cases h : R < 935
        · exact erdos1011PriceN41S10A4L7Range934 (by omega) hJ hsub
        ·
          by_cases h : R < 936
          · exact erdos1011PriceN41S10A4L7Range935 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range936 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_57

end ProofLab.Erdos1011N41
