import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange639
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange643
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange649
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange653
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange657
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange661

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_30 {R J : Nat}
    (hR : 639 ≤ R ∧ R < 663) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 643
  · exact erdos1011PriceN41S10A6L7EdgeRange639 (by omega) hJ hsub
  ·
    by_cases h : R < 649
    · exact erdos1011PriceN41S10A6L7EdgeRange643 (by omega) hJ hsub
    ·
      by_cases h : R < 653
      · exact erdos1011PriceN41S10A6L7EdgeRange649 (by omega) hJ hsub
      ·
        by_cases h : R < 657
        · exact erdos1011PriceN41S10A6L7EdgeRange653 (by omega) hJ hsub
        ·
          by_cases h : R < 661
          · exact erdos1011PriceN41S10A6L7EdgeRange657 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange661 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_30

end ProofLab.Erdos1011N41
