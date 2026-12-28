import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange747
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange748
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange749
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange750
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange751
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange752

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_45 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 754) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 748
  · exact erdos1011PriceN41S10A7L5EdgeRange747 (by omega) hJ hsub
  ·
    by_cases h : R < 749
    · exact erdos1011PriceN41S10A7L5EdgeRange748 (by omega) hJ hsub
    ·
      by_cases h : R < 750
      · exact erdos1011PriceN41S10A7L5EdgeRange749 (by omega) hJ hsub
      ·
        by_cases h : R < 751
        · exact erdos1011PriceN41S10A7L5EdgeRange750 (by omega) hJ hsub
        ·
          by_cases h : R < 752
          · exact erdos1011PriceN41S10A7L5EdgeRange751 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange752 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_45

end ProofLab.Erdos1011N41
