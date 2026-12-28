import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange73
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange83
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange91
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange97
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange104
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange109

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_1 {R J : Nat}
    (hR : 73 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 83
  · exact erdos1011PriceN41S10A7L5EdgeRange73 (by omega) hJ hsub
  ·
    by_cases h : R < 91
    · exact erdos1011PriceN41S10A7L5EdgeRange83 (by omega) hJ hsub
    ·
      by_cases h : R < 97
      · exact erdos1011PriceN41S10A7L5EdgeRange91 (by omega) hJ hsub
      ·
        by_cases h : R < 104
        · exact erdos1011PriceN41S10A7L5EdgeRange97 (by omega) hJ hsub
        ·
          by_cases h : R < 109
          · exact erdos1011PriceN41S10A7L5EdgeRange104 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange109 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_1

end ProofLab.Erdos1011N41
