import ProofLab.Erdos1011PriceN41S10A5L9Range575
import ProofLab.Erdos1011PriceN41S10A5L9Range581
import ProofLab.Erdos1011PriceN41S10A5L9Range586
import ProofLab.Erdos1011PriceN41S10A5L9Range590
import ProofLab.Erdos1011PriceN41S10A5L9Range594
import ProofLab.Erdos1011PriceN41S10A5L9Range597

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_21 {R J : Nat}
    (hR : 575 ≤ R ∧ R < 599) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 581
  · exact erdos1011PriceN41S10A5L9Range575 (by omega) hJ hsub
  ·
    by_cases h : R < 586
    · exact erdos1011PriceN41S10A5L9Range581 (by omega) hJ hsub
    ·
      by_cases h : R < 590
      · exact erdos1011PriceN41S10A5L9Range586 (by omega) hJ hsub
      ·
        by_cases h : R < 594
        · exact erdos1011PriceN41S10A5L9Range590 (by omega) hJ hsub
        ·
          by_cases h : R < 597
          · exact erdos1011PriceN41S10A5L9Range594 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range597 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_21

end ProofLab.Erdos1011N41
