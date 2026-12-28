import ProofLab.Erdos1011PriceN41S10A4L9Range749
import ProofLab.Erdos1011PriceN41S10A4L9Range750
import ProofLab.Erdos1011PriceN41S10A4L9Range751
import ProofLab.Erdos1011PriceN41S10A4L9Range752
import ProofLab.Erdos1011PriceN41S10A4L9Range755
import ProofLab.Erdos1011PriceN41S10A4L9Range757

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_33 {R J : Nat}
    (hR : 749 ≤ R ∧ R < 758) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 750
  · exact erdos1011PriceN41S10A4L9Range749 (by omega) hJ hsub
  ·
    by_cases h : R < 751
    · exact erdos1011PriceN41S10A4L9Range750 (by omega) hJ hsub
    ·
      by_cases h : R < 752
      · exact erdos1011PriceN41S10A4L9Range751 (by omega) hJ hsub
      ·
        by_cases h : R < 755
        · exact erdos1011PriceN41S10A4L9Range752 (by omega) hJ hsub
        ·
          by_cases h : R < 757
          · exact erdos1011PriceN41S10A4L9Range755 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range757 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_33

end ProofLab.Erdos1011N41
