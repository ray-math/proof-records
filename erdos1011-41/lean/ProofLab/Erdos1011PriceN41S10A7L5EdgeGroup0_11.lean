import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange310
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange313
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange316
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange318
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange321
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange328

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_11 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 333) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 313
  · exact erdos1011PriceN41S10A7L5EdgeRange310 (by omega) hJ hsub
  ·
    by_cases h : R < 316
    · exact erdos1011PriceN41S10A7L5EdgeRange313 (by omega) hJ hsub
    ·
      by_cases h : R < 318
      · exact erdos1011PriceN41S10A7L5EdgeRange316 (by omega) hJ hsub
      ·
        by_cases h : R < 321
        · exact erdos1011PriceN41S10A7L5EdgeRange318 (by omega) hJ hsub
        ·
          by_cases h : R < 328
          · exact erdos1011PriceN41S10A7L5EdgeRange321 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange328 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_11

end ProofLab.Erdos1011N41
