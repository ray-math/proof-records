import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange760
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange761
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange762
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange763
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange764
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange765

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_47 {R J : Nat}
    (hR : 760 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 761
  · exact erdos1011PriceN41S10A7L5EdgeRange760 (by omega) hJ hsub
  ·
    by_cases h : R < 762
    · exact erdos1011PriceN41S10A7L5EdgeRange761 (by omega) hJ hsub
    ·
      by_cases h : R < 763
      · exact erdos1011PriceN41S10A7L5EdgeRange762 (by omega) hJ hsub
      ·
        by_cases h : R < 764
        · exact erdos1011PriceN41S10A7L5EdgeRange763 (by omega) hJ hsub
        ·
          by_cases h : R < 765
          · exact erdos1011PriceN41S10A7L5EdgeRange764 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange765 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_47

end ProofLab.Erdos1011N41
