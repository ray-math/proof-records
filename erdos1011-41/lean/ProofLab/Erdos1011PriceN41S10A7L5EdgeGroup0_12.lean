import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange333
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange337
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange341
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange344
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange347
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange349

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_12 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 337
  · exact erdos1011PriceN41S10A7L5EdgeRange333 (by omega) hJ hsub
  ·
    by_cases h : R < 341
    · exact erdos1011PriceN41S10A7L5EdgeRange337 (by omega) hJ hsub
    ·
      by_cases h : R < 344
      · exact erdos1011PriceN41S10A7L5EdgeRange341 (by omega) hJ hsub
      ·
        by_cases h : R < 347
        · exact erdos1011PriceN41S10A7L5EdgeRange344 (by omega) hJ hsub
        ·
          by_cases h : R < 349
          · exact erdos1011PriceN41S10A7L5EdgeRange347 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange349 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_12

end ProofLab.Erdos1011N41
