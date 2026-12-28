import ProofLab.Erdos1011PriceN41S10A4L7Range972
import ProofLab.Erdos1011PriceN41S10A4L7Range973
import ProofLab.Erdos1011PriceN41S10A4L7Range974
import ProofLab.Erdos1011PriceN41S10A4L7Range975
import ProofLab.Erdos1011PriceN41S10A4L7Range976
import ProofLab.Erdos1011PriceN41S10A4L7Range978

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_63 {R J : Nat}
    (hR : 972 ≤ R ∧ R < 979) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 973
  · exact erdos1011PriceN41S10A4L7Range972 (by omega) hJ hsub
  ·
    by_cases h : R < 974
    · exact erdos1011PriceN41S10A4L7Range973 (by omega) hJ hsub
    ·
      by_cases h : R < 975
      · exact erdos1011PriceN41S10A4L7Range974 (by omega) hJ hsub
      ·
        by_cases h : R < 976
        · exact erdos1011PriceN41S10A4L7Range975 (by omega) hJ hsub
        ·
          by_cases h : R < 978
          · exact erdos1011PriceN41S10A4L7Range976 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range978 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_63

end ProofLab.Erdos1011N41
