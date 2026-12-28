import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1012
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1013
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1014
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1015
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1016
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1017

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_77 {R J : Nat}
    (hR : 1012 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 1013
  · exact erdos1011PriceN41S10A7L5EdgeRange1012 (by omega) hJ hsub
  ·
    by_cases h : R < 1014
    · exact erdos1011PriceN41S10A7L5EdgeRange1013 (by omega) hJ hsub
    ·
      by_cases h : R < 1015
      · exact erdos1011PriceN41S10A7L5EdgeRange1014 (by omega) hJ hsub
      ·
        by_cases h : R < 1016
        · exact erdos1011PriceN41S10A7L5EdgeRange1015 (by omega) hJ hsub
        ·
          by_cases h : R < 1017
          · exact erdos1011PriceN41S10A7L5EdgeRange1016 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange1017 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_77

end ProofLab.Erdos1011N41
