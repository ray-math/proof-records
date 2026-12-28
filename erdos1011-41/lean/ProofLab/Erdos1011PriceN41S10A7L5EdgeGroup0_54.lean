import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange846
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange847
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange849
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange851
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange853
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange854

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_54 {R J : Nat}
    (hR : 846 ≤ R ∧ R < 855) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 847
  · exact erdos1011PriceN41S10A7L5EdgeRange846 (by omega) hJ hsub
  ·
    by_cases h : R < 849
    · exact erdos1011PriceN41S10A7L5EdgeRange847 (by omega) hJ hsub
    ·
      by_cases h : R < 851
      · exact erdos1011PriceN41S10A7L5EdgeRange849 (by omega) hJ hsub
      ·
        by_cases h : R < 853
        · exact erdos1011PriceN41S10A7L5EdgeRange851 (by omega) hJ hsub
        ·
          by_cases h : R < 854
          · exact erdos1011PriceN41S10A7L5EdgeRange853 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange854 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_54

end ProofLab.Erdos1011N41
