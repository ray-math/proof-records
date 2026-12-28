import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange723
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange725
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange726
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange727
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange728
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange730

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_36 {R J : Nat}
    (hR : 723 ≤ R ∧ R < 731) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 725
  · exact erdos1011PriceN41S10A6L7EdgeRange723 (by omega) hJ hsub
  ·
    by_cases h : R < 726
    · exact erdos1011PriceN41S10A6L7EdgeRange725 (by omega) hJ hsub
    ·
      by_cases h : R < 727
      · exact erdos1011PriceN41S10A6L7EdgeRange726 (by omega) hJ hsub
      ·
        by_cases h : R < 728
        · exact erdos1011PriceN41S10A6L7EdgeRange727 (by omega) hJ hsub
        ·
          by_cases h : R < 730
          · exact erdos1011PriceN41S10A6L7EdgeRange728 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange730 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_36

end ProofLab.Erdos1011N41
