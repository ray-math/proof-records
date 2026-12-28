import ProofLab.Erdos1011PriceN41S10A4L9Range731
import ProofLab.Erdos1011PriceN41S10A4L9Range732
import ProofLab.Erdos1011PriceN41S10A4L9Range733
import ProofLab.Erdos1011PriceN41S10A4L9Range734
import ProofLab.Erdos1011PriceN41S10A4L9Range735
import ProofLab.Erdos1011PriceN41S10A4L9Range736

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_31 {R J : Nat}
    (hR : 731 ≤ R ∧ R < 740) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 732
  · exact erdos1011PriceN41S10A4L9Range731 (by omega) hJ hsub
  ·
    by_cases h : R < 733
    · exact erdos1011PriceN41S10A4L9Range732 (by omega) hJ hsub
    ·
      by_cases h : R < 734
      · exact erdos1011PriceN41S10A4L9Range733 (by omega) hJ hsub
      ·
        by_cases h : R < 735
        · exact erdos1011PriceN41S10A4L9Range734 (by omega) hJ hsub
        ·
          by_cases h : R < 736
          · exact erdos1011PriceN41S10A4L9Range735 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range736 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_31

end ProofLab.Erdos1011N41
