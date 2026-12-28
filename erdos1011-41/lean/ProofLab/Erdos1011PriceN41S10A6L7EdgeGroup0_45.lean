import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange817
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange819
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange821
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange822
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange823
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange825

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_45 {R J : Nat}
    (hR : 817 ≤ R ∧ R < 827) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 819
  · exact erdos1011PriceN41S10A6L7EdgeRange817 (by omega) hJ hsub
  ·
    by_cases h : R < 821
    · exact erdos1011PriceN41S10A6L7EdgeRange819 (by omega) hJ hsub
    ·
      by_cases h : R < 822
      · exact erdos1011PriceN41S10A6L7EdgeRange821 (by omega) hJ hsub
      ·
        by_cases h : R < 823
        · exact erdos1011PriceN41S10A6L7EdgeRange822 (by omega) hJ hsub
        ·
          by_cases h : R < 825
          · exact erdos1011PriceN41S10A6L7EdgeRange823 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange825 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_45

end ProofLab.Erdos1011N41
