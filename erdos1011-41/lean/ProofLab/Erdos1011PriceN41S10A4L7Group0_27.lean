import ProofLab.Erdos1011PriceN41S10A4L7Range591
import ProofLab.Erdos1011PriceN41S10A4L7Range596
import ProofLab.Erdos1011PriceN41S10A4L7Range599
import ProofLab.Erdos1011PriceN41S10A4L7Range602
import ProofLab.Erdos1011PriceN41S10A4L7Range605
import ProofLab.Erdos1011PriceN41S10A4L7Range607

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_27 {R J : Nat}
    (hR : 591 ≤ R ∧ R < 611) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 596
  · exact erdos1011PriceN41S10A4L7Range591 (by omega) hJ hsub
  ·
    by_cases h : R < 599
    · exact erdos1011PriceN41S10A4L7Range596 (by omega) hJ hsub
    ·
      by_cases h : R < 602
      · exact erdos1011PriceN41S10A4L7Range599 (by omega) hJ hsub
      ·
        by_cases h : R < 605
        · exact erdos1011PriceN41S10A4L7Range602 (by omega) hJ hsub
        ·
          by_cases h : R < 607
          · exact erdos1011PriceN41S10A4L7Range605 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range607 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_27

end ProofLab.Erdos1011N41
