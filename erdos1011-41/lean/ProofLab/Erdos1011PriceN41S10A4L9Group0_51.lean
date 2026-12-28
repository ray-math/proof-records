import ProofLab.Erdos1011PriceN41S10A4L9Range950
import ProofLab.Erdos1011PriceN41S10A4L9Range951
import ProofLab.Erdos1011PriceN41S10A4L9Range952
import ProofLab.Erdos1011PriceN41S10A4L9Range954
import ProofLab.Erdos1011PriceN41S10A4L9Range955
import ProofLab.Erdos1011PriceN41S10A4L9Range956

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_51 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 957) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 951
  · exact erdos1011PriceN41S10A4L9Range950 (by omega) hJ hsub
  ·
    by_cases h : R < 952
    · exact erdos1011PriceN41S10A4L9Range951 (by omega) hJ hsub
    ·
      by_cases h : R < 954
      · exact erdos1011PriceN41S10A4L9Range952 (by omega) hJ hsub
      ·
        by_cases h : R < 955
        · exact erdos1011PriceN41S10A4L9Range954 (by omega) hJ hsub
        ·
          by_cases h : R < 956
          · exact erdos1011PriceN41S10A4L9Range955 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range956 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_51

end ProofLab.Erdos1011N41
