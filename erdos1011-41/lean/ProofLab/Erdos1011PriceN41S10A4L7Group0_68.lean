import ProofLab.Erdos1011PriceN41S10A4L7Range1004
import ProofLab.Erdos1011PriceN41S10A4L7Range1005
import ProofLab.Erdos1011PriceN41S10A4L7Range1006
import ProofLab.Erdos1011PriceN41S10A4L7Range1007
import ProofLab.Erdos1011PriceN41S10A4L7Range1008
import ProofLab.Erdos1011PriceN41S10A4L7Range1009

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_68 {R J : Nat}
    (hR : 1004 ≤ R ∧ R < 1010) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 1005
  · exact erdos1011PriceN41S10A4L7Range1004 (by omega) hJ hsub
  ·
    by_cases h : R < 1006
    · exact erdos1011PriceN41S10A4L7Range1005 (by omega) hJ hsub
    ·
      by_cases h : R < 1007
      · exact erdos1011PriceN41S10A4L7Range1006 (by omega) hJ hsub
      ·
        by_cases h : R < 1008
        · exact erdos1011PriceN41S10A4L7Range1007 (by omega) hJ hsub
        ·
          by_cases h : R < 1009
          · exact erdos1011PriceN41S10A4L7Range1008 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range1009 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_68

end ProofLab.Erdos1011N41
