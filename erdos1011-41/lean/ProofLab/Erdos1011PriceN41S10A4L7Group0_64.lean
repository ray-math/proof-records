import ProofLab.Erdos1011PriceN41S10A4L7Range979
import ProofLab.Erdos1011PriceN41S10A4L7Range980
import ProofLab.Erdos1011PriceN41S10A4L7Range981
import ProofLab.Erdos1011PriceN41S10A4L7Range982
import ProofLab.Erdos1011PriceN41S10A4L7Range983
import ProofLab.Erdos1011PriceN41S10A4L7Range984

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_64 {R J : Nat}
    (hR : 979 ≤ R ∧ R < 985) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 980
  · exact erdos1011PriceN41S10A4L7Range979 (by omega) hJ hsub
  ·
    by_cases h : R < 981
    · exact erdos1011PriceN41S10A4L7Range980 (by omega) hJ hsub
    ·
      by_cases h : R < 982
      · exact erdos1011PriceN41S10A4L7Range981 (by omega) hJ hsub
      ·
        by_cases h : R < 983
        · exact erdos1011PriceN41S10A4L7Range982 (by omega) hJ hsub
        ·
          by_cases h : R < 984
          · exact erdos1011PriceN41S10A4L7Range983 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range984 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_64

end ProofLab.Erdos1011N41
