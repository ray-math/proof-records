import ProofLab.Erdos1011PriceN41S10A4L7Range903
import ProofLab.Erdos1011PriceN41S10A4L7Range905
import ProofLab.Erdos1011PriceN41S10A4L7Range907
import ProofLab.Erdos1011PriceN41S10A4L7Range909
import ProofLab.Erdos1011PriceN41S10A4L7Range910
import ProofLab.Erdos1011PriceN41S10A4L7Range911

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_54 {R J : Nat}
    (hR : 903 ≤ R ∧ R < 913) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 905
  · exact erdos1011PriceN41S10A4L7Range903 (by omega) hJ hsub
  ·
    by_cases h : R < 907
    · exact erdos1011PriceN41S10A4L7Range905 (by omega) hJ hsub
    ·
      by_cases h : R < 909
      · exact erdos1011PriceN41S10A4L7Range907 (by omega) hJ hsub
      ·
        by_cases h : R < 910
        · exact erdos1011PriceN41S10A4L7Range909 (by omega) hJ hsub
        ·
          by_cases h : R < 911
          · exact erdos1011PriceN41S10A4L7Range910 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range911 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_54

end ProofLab.Erdos1011N41
