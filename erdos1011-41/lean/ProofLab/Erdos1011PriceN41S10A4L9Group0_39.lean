import ProofLab.Erdos1011PriceN41S10A4L9Range831
import ProofLab.Erdos1011PriceN41S10A4L9Range833
import ProofLab.Erdos1011PriceN41S10A4L9Range837
import ProofLab.Erdos1011PriceN41S10A4L9Range840
import ProofLab.Erdos1011PriceN41S10A4L9Range843
import ProofLab.Erdos1011PriceN41S10A4L9Range845

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_39 {R J : Nat}
    (hR : 831 ≤ R ∧ R < 847) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 833
  · exact erdos1011PriceN41S10A4L9Range831 (by omega) hJ hsub
  ·
    by_cases h : R < 837
    · exact erdos1011PriceN41S10A4L9Range833 (by omega) hJ hsub
    ·
      by_cases h : R < 840
      · exact erdos1011PriceN41S10A4L9Range837 (by omega) hJ hsub
      ·
        by_cases h : R < 843
        · exact erdos1011PriceN41S10A4L9Range840 (by omega) hJ hsub
        ·
          by_cases h : R < 845
          · exact erdos1011PriceN41S10A4L9Range843 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range845 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_39

end ProofLab.Erdos1011N41
