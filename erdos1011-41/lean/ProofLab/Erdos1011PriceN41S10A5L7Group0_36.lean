import ProofLab.Erdos1011PriceN41S10A5L7Range723
import ProofLab.Erdos1011PriceN41S10A5L7Range725
import ProofLab.Erdos1011PriceN41S10A5L7Range726
import ProofLab.Erdos1011PriceN41S10A5L7Range727
import ProofLab.Erdos1011PriceN41S10A5L7Range728
import ProofLab.Erdos1011PriceN41S10A5L7Range730

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_36 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 731) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 725
  · exact erdos1011PriceN41S10A5L7Range723 (by omega) hJ hsub
  ·
    by_cases h : R < 726
    · exact erdos1011PriceN41S10A5L7Range725 (by omega) hJ hsub
    ·
      by_cases h : R < 727
      · exact erdos1011PriceN41S10A5L7Range726 (by omega) hJ hsub
      ·
        by_cases h : R < 728
        · exact erdos1011PriceN41S10A5L7Range727 (by omega) hJ hsub
        ·
          by_cases h : R < 730
          · exact erdos1011PriceN41S10A5L7Range728 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range730 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_36

end ProofLab.Erdos1011N41
