import ProofLab.Erdos1011PriceN41S10A5L7Range639
import ProofLab.Erdos1011PriceN41S10A5L7Range643
import ProofLab.Erdos1011PriceN41S10A5L7Range649
import ProofLab.Erdos1011PriceN41S10A5L7Range653
import ProofLab.Erdos1011PriceN41S10A5L7Range657
import ProofLab.Erdos1011PriceN41S10A5L7Range661

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_30 {R J : Nat}
    (hR : 639 ≤ R ∧ R < 663) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 643
  · exact erdos1011PriceN41S10A5L7Range639 (by omega) hJ hsub
  ·
    by_cases h : R < 649
    · exact erdos1011PriceN41S10A5L7Range643 (by omega) hJ hsub
    ·
      by_cases h : R < 653
      · exact erdos1011PriceN41S10A5L7Range649 (by omega) hJ hsub
      ·
        by_cases h : R < 657
        · exact erdos1011PriceN41S10A5L7Range653 (by omega) hJ hsub
        ·
          by_cases h : R < 661
          · exact erdos1011PriceN41S10A5L7Range657 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range661 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_30

end ProofLab.Erdos1011N41
