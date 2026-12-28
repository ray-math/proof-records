import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange393
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange397
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange401
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange405
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange407
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange410

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_13 {R J : Nat}
    (hR : 393 ≤ R ∧ R < 413) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 397
  · exact erdos1011PriceN41S10A6L7EdgeRange393 (by omega) hJ hsub
  ·
    by_cases h : R < 401
    · exact erdos1011PriceN41S10A6L7EdgeRange397 (by omega) hJ hsub
    ·
      by_cases h : R < 405
      · exact erdos1011PriceN41S10A6L7EdgeRange401 (by omega) hJ hsub
      ·
        by_cases h : R < 407
        · exact erdos1011PriceN41S10A6L7EdgeRange405 (by omega) hJ hsub
        ·
          by_cases h : R < 410
          · exact erdos1011PriceN41S10A6L7EdgeRange407 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange410 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_13

end ProofLab.Erdos1011N41
