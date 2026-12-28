import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange851
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange853
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange854
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange855
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange856
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange858

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_48 {R J : Nat}
    (hR : 851 ≤ R ∧ R < 859) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 853
  · exact erdos1011PriceN41S10A6L7EdgeRange851 (by omega) hJ hsub
  ·
    by_cases h : R < 854
    · exact erdos1011PriceN41S10A6L7EdgeRange853 (by omega) hJ hsub
    ·
      by_cases h : R < 855
      · exact erdos1011PriceN41S10A6L7EdgeRange854 (by omega) hJ hsub
      ·
        by_cases h : R < 856
        · exact erdos1011PriceN41S10A6L7EdgeRange855 (by omega) hJ hsub
        ·
          by_cases h : R < 858
          · exact erdos1011PriceN41S10A6L7EdgeRange856 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange858 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_48

end ProofLab.Erdos1011N41
