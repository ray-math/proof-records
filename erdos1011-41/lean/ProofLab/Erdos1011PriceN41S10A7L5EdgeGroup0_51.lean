import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange817
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange819
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange821
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange822
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange823
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange824

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_51 {R J : Nat}
    (hR : 817 ≤ R ∧ R < 826) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 819
  · exact erdos1011PriceN41S10A7L5EdgeRange817 (by omega) hJ hsub
  ·
    by_cases h : R < 821
    · exact erdos1011PriceN41S10A7L5EdgeRange819 (by omega) hJ hsub
    ·
      by_cases h : R < 822
      · exact erdos1011PriceN41S10A7L5EdgeRange821 (by omega) hJ hsub
      ·
        by_cases h : R < 823
        · exact erdos1011PriceN41S10A7L5EdgeRange822 (by omega) hJ hsub
        ·
          by_cases h : R < 824
          · exact erdos1011PriceN41S10A7L5EdgeRange823 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange824 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_51

end ProofLab.Erdos1011N41
