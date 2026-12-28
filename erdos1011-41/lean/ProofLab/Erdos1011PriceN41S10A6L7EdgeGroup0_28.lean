import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange607
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange611
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange615
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange619
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange622
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange625

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_28 {R J : Nat}
    (hR : 607 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 611
  · exact erdos1011PriceN41S10A6L7EdgeRange607 (by omega) hJ hsub
  ·
    by_cases h : R < 615
    · exact erdos1011PriceN41S10A6L7EdgeRange611 (by omega) hJ hsub
    ·
      by_cases h : R < 619
      · exact erdos1011PriceN41S10A6L7EdgeRange615 (by omega) hJ hsub
      ·
        by_cases h : R < 622
        · exact erdos1011PriceN41S10A6L7EdgeRange619 (by omega) hJ hsub
        ·
          by_cases h : R < 625
          · exact erdos1011PriceN41S10A6L7EdgeRange622 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange625 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_28

end ProofLab.Erdos1011N41
