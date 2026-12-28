import ProofLab.Erdos1011PriceN41S10A4L5Range671
import ProofLab.Erdos1011PriceN41S10A4L5Range675
import ProofLab.Erdos1011PriceN41S10A4L5Range678
import ProofLab.Erdos1011PriceN41S10A4L5Range681
import ProofLab.Erdos1011PriceN41S10A4L5Range683
import ProofLab.Erdos1011PriceN41S10A4L5Range685

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_37 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 686) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 675
  · exact erdos1011PriceN41S10A4L5Range671 (by omega) hJ hsub
  ·
    by_cases h : R < 678
    · exact erdos1011PriceN41S10A4L5Range675 (by omega) hJ hsub
    ·
      by_cases h : R < 681
      · exact erdos1011PriceN41S10A4L5Range678 (by omega) hJ hsub
      ·
        by_cases h : R < 683
        · exact erdos1011PriceN41S10A4L5Range681 (by omega) hJ hsub
        ·
          by_cases h : R < 685
          · exact erdos1011PriceN41S10A4L5Range683 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range685 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_37

end ProofLab.Erdos1011N41
