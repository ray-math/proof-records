import ProofLab.Erdos1011PriceN41S10A4L5Range896
import ProofLab.Erdos1011PriceN41S10A4L5Range901
import ProofLab.Erdos1011PriceN41S10A4L5Range903
import ProofLab.Erdos1011PriceN41S10A4L5Range905
import ProofLab.Erdos1011PriceN41S10A4L5Range907
import ProofLab.Erdos1011PriceN41S10A4L5Range909

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_61 {R J : Nat}
    (hR : 896 ≤ R ∧ R < 910) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 901
  · exact erdos1011PriceN41S10A4L5Range896 (by omega) hJ hsub
  ·
    by_cases h : R < 903
    · exact erdos1011PriceN41S10A4L5Range901 (by omega) hJ hsub
    ·
      by_cases h : R < 905
      · exact erdos1011PriceN41S10A4L5Range903 (by omega) hJ hsub
      ·
        by_cases h : R < 907
        · exact erdos1011PriceN41S10A4L5Range905 (by omega) hJ hsub
        ·
          by_cases h : R < 909
          · exact erdos1011PriceN41S10A4L5Range907 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range909 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_61

end ProofLab.Erdos1011N41
