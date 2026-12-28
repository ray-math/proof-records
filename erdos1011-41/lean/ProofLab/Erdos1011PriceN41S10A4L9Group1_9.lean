import ProofLab.Erdos1011PriceN41S10A4L9Group0_54
import ProofLab.Erdos1011PriceN41S10A4L9Group0_55
import ProofLab.Erdos1011PriceN41S10A4L9Group0_56
import ProofLab.Erdos1011PriceN41S10A4L9Group0_57
import ProofLab.Erdos1011PriceN41S10A4L9Group0_58
import ProofLab.Erdos1011PriceN41S10A4L9Group0_59

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group1_9 {R J : Nat}
    (hR : 978 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 984
  · exact erdos1011PriceN41S10A4L9Group0_54 (by omega) hJ hsub
  ·
    by_cases h : R < 991
    · exact erdos1011PriceN41S10A4L9Group0_55 (by omega) hJ hsub
    ·
      by_cases h : R < 1000
      · exact erdos1011PriceN41S10A4L9Group0_56 (by omega) hJ hsub
      ·
        by_cases h : R < 1006
        · exact erdos1011PriceN41S10A4L9Group0_57 (by omega) hJ hsub
        ·
          by_cases h : R < 1013
          · exact erdos1011PriceN41S10A4L9Group0_58 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Group0_59 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group1_9

end ProofLab.Erdos1011N41
