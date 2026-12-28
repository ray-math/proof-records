import ProofLab.Erdos1011PriceN41S10A4L7Range998
import ProofLab.Erdos1011PriceN41S10A4L7Range999
import ProofLab.Erdos1011PriceN41S10A4L7Range1000
import ProofLab.Erdos1011PriceN41S10A4L7Range1001
import ProofLab.Erdos1011PriceN41S10A4L7Range1002
import ProofLab.Erdos1011PriceN41S10A4L7Range1003

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_67 {R J : Nat}
    (hR : 998 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 999
  · exact erdos1011PriceN41S10A4L7Range998 (by omega) hJ hsub
  ·
    by_cases h : R < 1000
    · exact erdos1011PriceN41S10A4L7Range999 (by omega) hJ hsub
    ·
      by_cases h : R < 1001
      · exact erdos1011PriceN41S10A4L7Range1000 (by omega) hJ hsub
      ·
        by_cases h : R < 1002
        · exact erdos1011PriceN41S10A4L7Range1001 (by omega) hJ hsub
        ·
          by_cases h : R < 1003
          · exact erdos1011PriceN41S10A4L7Range1002 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range1003 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_67

end ProofLab.Erdos1011N41
