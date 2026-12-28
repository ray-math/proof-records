import ProofLab.Erdos1011PriceN41S10A5L9Range717
import ProofLab.Erdos1011PriceN41S10A5L9Range719
import ProofLab.Erdos1011PriceN41S10A5L9Range721
import ProofLab.Erdos1011PriceN41S10A5L9Range723
import ProofLab.Erdos1011PriceN41S10A5L9Range725
import ProofLab.Erdos1011PriceN41S10A5L9Range726

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_30 {R J : Nat}
    (hR : 717 ≤ R ∧ R < 727) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 719
  · exact erdos1011PriceN41S10A5L9Range717 (by omega) hJ hsub
  ·
    by_cases h : R < 721
    · exact erdos1011PriceN41S10A5L9Range719 (by omega) hJ hsub
    ·
      by_cases h : R < 723
      · exact erdos1011PriceN41S10A5L9Range721 (by omega) hJ hsub
      ·
        by_cases h : R < 725
        · exact erdos1011PriceN41S10A5L9Range723 (by omega) hJ hsub
        ·
          by_cases h : R < 726
          · exact erdos1011PriceN41S10A5L9Range725 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range726 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_30

end ProofLab.Erdos1011N41
