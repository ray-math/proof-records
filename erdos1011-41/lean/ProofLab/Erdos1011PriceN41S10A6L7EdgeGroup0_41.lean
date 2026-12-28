import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange761
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange762
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange763
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange764
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange765
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange766

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_41 {R J : Nat}
    (hR : 761 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 762
  · exact erdos1011PriceN41S10A6L7EdgeRange761 (by omega) hJ hsub
  ·
    by_cases h : R < 763
    · exact erdos1011PriceN41S10A6L7EdgeRange762 (by omega) hJ hsub
    ·
      by_cases h : R < 764
      · exact erdos1011PriceN41S10A6L7EdgeRange763 (by omega) hJ hsub
      ·
        by_cases h : R < 765
        · exact erdos1011PriceN41S10A6L7EdgeRange764 (by omega) hJ hsub
        ·
          by_cases h : R < 766
          · exact erdos1011PriceN41S10A6L7EdgeRange765 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange766 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_41

end ProofLab.Erdos1011N41
