import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange235
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange237
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange238
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange239
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange241
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange243

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_7 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 237
  · exact erdos1011PriceN41S10A7L5EdgeRange235 (by omega) hJ hsub
  ·
    by_cases h : R < 238
    · exact erdos1011PriceN41S10A7L5EdgeRange237 (by omega) hJ hsub
    ·
      by_cases h : R < 239
      · exact erdos1011PriceN41S10A7L5EdgeRange238 (by omega) hJ hsub
      ·
        by_cases h : R < 241
        · exact erdos1011PriceN41S10A7L5EdgeRange239 (by omega) hJ hsub
        ·
          by_cases h : R < 243
          · exact erdos1011PriceN41S10A7L5EdgeRange241 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange243 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_7

end ProofLab.Erdos1011N41
