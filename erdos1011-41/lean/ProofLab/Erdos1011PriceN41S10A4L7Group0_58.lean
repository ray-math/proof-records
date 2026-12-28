import ProofLab.Erdos1011PriceN41S10A4L7Range937
import ProofLab.Erdos1011PriceN41S10A4L7Range938
import ProofLab.Erdos1011PriceN41S10A4L7Range939
import ProofLab.Erdos1011PriceN41S10A4L7Range940
import ProofLab.Erdos1011PriceN41S10A4L7Range941
import ProofLab.Erdos1011PriceN41S10A4L7Range942

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_58 {R J : Nat}
    (hR : 937 ≤ R ∧ R < 943) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 938
  · exact erdos1011PriceN41S10A4L7Range937 (by omega) hJ hsub
  ·
    by_cases h : R < 939
    · exact erdos1011PriceN41S10A4L7Range938 (by omega) hJ hsub
    ·
      by_cases h : R < 940
      · exact erdos1011PriceN41S10A4L7Range939 (by omega) hJ hsub
      ·
        by_cases h : R < 941
        · exact erdos1011PriceN41S10A4L7Range940 (by omega) hJ hsub
        ·
          by_cases h : R < 942
          · exact erdos1011PriceN41S10A4L7Range941 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range942 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_58

end ProofLab.Erdos1011N41
