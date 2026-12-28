import ProofLab.Erdos1011PriceN41S10A5L7Range895
import ProofLab.Erdos1011PriceN41S10A5L7Range896
import ProofLab.Erdos1011PriceN41S10A5L7Range901
import ProofLab.Erdos1011PriceN41S10A5L7Range903
import ProofLab.Erdos1011PriceN41S10A5L7Range905
import ProofLab.Erdos1011PriceN41S10A5L7Range907

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_54 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 909) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 896
  · exact erdos1011PriceN41S10A5L7Range895 (by omega) hJ hsub
  ·
    by_cases h : R < 901
    · exact erdos1011PriceN41S10A5L7Range896 (by omega) hJ hsub
    ·
      by_cases h : R < 903
      · exact erdos1011PriceN41S10A5L7Range901 (by omega) hJ hsub
      ·
        by_cases h : R < 905
        · exact erdos1011PriceN41S10A5L7Range903 (by omega) hJ hsub
        ·
          by_cases h : R < 907
          · exact erdos1011PriceN41S10A5L7Range905 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range907 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_54

end ProofLab.Erdos1011N41
