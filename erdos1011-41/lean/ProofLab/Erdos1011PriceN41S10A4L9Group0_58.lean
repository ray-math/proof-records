import ProofLab.Erdos1011PriceN41S10A4L9Range1006
import ProofLab.Erdos1011PriceN41S10A4L9Range1007
import ProofLab.Erdos1011PriceN41S10A4L9Range1008
import ProofLab.Erdos1011PriceN41S10A4L9Range1010
import ProofLab.Erdos1011PriceN41S10A4L9Range1011
import ProofLab.Erdos1011PriceN41S10A4L9Range1012

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_58 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1013) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 1007
  · exact erdos1011PriceN41S10A4L9Range1006 (by omega) hJ hsub
  ·
    by_cases h : R < 1008
    · exact erdos1011PriceN41S10A4L9Range1007 (by omega) hJ hsub
    ·
      by_cases h : R < 1010
      · exact erdos1011PriceN41S10A4L9Range1008 (by omega) hJ hsub
      ·
        by_cases h : R < 1011
        · exact erdos1011PriceN41S10A4L9Range1010 (by omega) hJ hsub
        ·
          by_cases h : R < 1012
          · exact erdos1011PriceN41S10A4L9Range1011 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range1012 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_58

end ProofLab.Erdos1011N41
