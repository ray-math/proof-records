import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange702
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange703
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange704
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange709
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange711
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange713

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_40 {R J : Nat}
    (hR : 702 ≤ R ∧ R < 715) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 703
  · exact erdos1011PriceN41S10A7L5EdgeRange702 (by omega) hJ hsub
  ·
    by_cases h : R < 704
    · exact erdos1011PriceN41S10A7L5EdgeRange703 (by omega) hJ hsub
    ·
      by_cases h : R < 709
      · exact erdos1011PriceN41S10A7L5EdgeRange704 (by omega) hJ hsub
      ·
        by_cases h : R < 711
        · exact erdos1011PriceN41S10A7L5EdgeRange709 (by omega) hJ hsub
        ·
          by_cases h : R < 713
          · exact erdos1011PriceN41S10A7L5EdgeRange711 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange713 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_40

end ProofLab.Erdos1011N41
