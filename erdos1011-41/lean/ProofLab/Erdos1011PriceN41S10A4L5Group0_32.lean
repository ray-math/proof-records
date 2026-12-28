import ProofLab.Erdos1011PriceN41S10A4L5Range603
import ProofLab.Erdos1011PriceN41S10A4L5Range605
import ProofLab.Erdos1011PriceN41S10A4L5Range607
import ProofLab.Erdos1011PriceN41S10A4L5Range611
import ProofLab.Erdos1011PriceN41S10A4L5Range614
import ProofLab.Erdos1011PriceN41S10A4L5Range617

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_32 {R J : Nat}
    (hR : 603 ≤ R ∧ R < 619) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 605
  · exact erdos1011PriceN41S10A4L5Range603 (by omega) hJ hsub
  ·
    by_cases h : R < 607
    · exact erdos1011PriceN41S10A4L5Range605 (by omega) hJ hsub
    ·
      by_cases h : R < 611
      · exact erdos1011PriceN41S10A4L5Range607 (by omega) hJ hsub
      ·
        by_cases h : R < 614
        · exact erdos1011PriceN41S10A4L5Range611 (by omega) hJ hsub
        ·
          by_cases h : R < 617
          · exact erdos1011PriceN41S10A4L5Range614 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range617 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_32

end ProofLab.Erdos1011N41
