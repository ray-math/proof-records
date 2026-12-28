import ProofLab.Erdos1011PriceN41S10A4L9Range669
import ProofLab.Erdos1011PriceN41S10A4L9Range671
import ProofLab.Erdos1011PriceN41S10A4L9Range674
import ProofLab.Erdos1011PriceN41S10A4L9Range677
import ProofLab.Erdos1011PriceN41S10A4L9Range679
import ProofLab.Erdos1011PriceN41S10A4L9Range681

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_26 {R J : Nat}
    (hR : 669 ≤ R ∧ R < 683) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 671
  · exact erdos1011PriceN41S10A4L9Range669 (by omega) hJ hsub
  ·
    by_cases h : R < 674
    · exact erdos1011PriceN41S10A4L9Range671 (by omega) hJ hsub
    ·
      by_cases h : R < 677
      · exact erdos1011PriceN41S10A4L9Range674 (by omega) hJ hsub
      ·
        by_cases h : R < 679
        · exact erdos1011PriceN41S10A4L9Range677 (by omega) hJ hsub
        ·
          by_cases h : R < 681
          · exact erdos1011PriceN41S10A4L9Range679 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range681 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_26

end ProofLab.Erdos1011N41
