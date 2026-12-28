import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange561
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange566
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange570
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange573
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange575
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange581

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_26 {R J : Nat}
    (hR : 561 ≤ R ∧ R < 587) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 566
  · exact erdos1011PriceN41S10A6L7EdgeRange561 (by omega) hJ hsub
  ·
    by_cases h : R < 570
    · exact erdos1011PriceN41S10A6L7EdgeRange566 (by omega) hJ hsub
    ·
      by_cases h : R < 573
      · exact erdos1011PriceN41S10A6L7EdgeRange570 (by omega) hJ hsub
      ·
        by_cases h : R < 575
        · exact erdos1011PriceN41S10A6L7EdgeRange573 (by omega) hJ hsub
        ·
          by_cases h : R < 581
          · exact erdos1011PriceN41S10A6L7EdgeRange575 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange581 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_26

end ProofLab.Erdos1011N41
