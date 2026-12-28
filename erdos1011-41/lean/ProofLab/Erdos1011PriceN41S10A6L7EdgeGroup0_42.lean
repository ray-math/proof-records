import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange767
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange768
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange776
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange781
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange785
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange789

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_42 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 791) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 768
  · exact erdos1011PriceN41S10A6L7EdgeRange767 (by omega) hJ hsub
  ·
    by_cases h : R < 776
    · exact erdos1011PriceN41S10A6L7EdgeRange768 (by omega) hJ hsub
    ·
      by_cases h : R < 781
      · exact erdos1011PriceN41S10A6L7EdgeRange776 (by omega) hJ hsub
      ·
        by_cases h : R < 785
        · exact erdos1011PriceN41S10A6L7EdgeRange781 (by omega) hJ hsub
        ·
          by_cases h : R < 789
          · exact erdos1011PriceN41S10A6L7EdgeRange785 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange789 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_42

end ProofLab.Erdos1011N41
