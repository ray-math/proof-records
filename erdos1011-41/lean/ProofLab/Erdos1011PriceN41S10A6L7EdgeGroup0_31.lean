import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange663
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange666
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange669
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange671
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange674
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange677

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_31 {R J : Nat}
    (hR : 663 ≤ R ∧ R < 679) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 666
  · exact erdos1011PriceN41S10A6L7EdgeRange663 (by omega) hJ hsub
  ·
    by_cases h : R < 669
    · exact erdos1011PriceN41S10A6L7EdgeRange666 (by omega) hJ hsub
    ·
      by_cases h : R < 671
      · exact erdos1011PriceN41S10A6L7EdgeRange669 (by omega) hJ hsub
      ·
        by_cases h : R < 674
        · exact erdos1011PriceN41S10A6L7EdgeRange671 (by omega) hJ hsub
        ·
          by_cases h : R < 677
          · exact erdos1011PriceN41S10A6L7EdgeRange674 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange677 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_31

end ProofLab.Erdos1011N41
