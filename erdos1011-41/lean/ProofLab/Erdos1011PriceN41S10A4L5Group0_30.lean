import ProofLab.Erdos1011PriceN41S10A4L5Range558
import ProofLab.Erdos1011PriceN41S10A4L5Range562
import ProofLab.Erdos1011PriceN41S10A4L5Range566
import ProofLab.Erdos1011PriceN41S10A4L5Range569
import ProofLab.Erdos1011PriceN41S10A4L5Range572
import ProofLab.Erdos1011PriceN41S10A4L5Range574

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_30 {R J : Nat}
    (hR : 558 ≤ R ∧ R < 577) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 562
  · exact erdos1011PriceN41S10A4L5Range558 (by omega) hJ hsub
  ·
    by_cases h : R < 566
    · exact erdos1011PriceN41S10A4L5Range562 (by omega) hJ hsub
    ·
      by_cases h : R < 569
      · exact erdos1011PriceN41S10A4L5Range566 (by omega) hJ hsub
      ·
        by_cases h : R < 572
        · exact erdos1011PriceN41S10A4L5Range569 (by omega) hJ hsub
        ·
          by_cases h : R < 574
          · exact erdos1011PriceN41S10A4L5Range572 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range574 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_30

end ProofLab.Erdos1011N41
