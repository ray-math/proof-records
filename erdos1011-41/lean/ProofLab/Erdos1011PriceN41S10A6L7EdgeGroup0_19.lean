import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange470
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange471
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange472
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange474
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange475
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange476

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_19 {R J : Nat}
    (hR : 470 ≤ R ∧ R < 477) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 471
  · exact erdos1011PriceN41S10A6L7EdgeRange470 (by omega) hJ hsub
  ·
    by_cases h : R < 472
    · exact erdos1011PriceN41S10A6L7EdgeRange471 (by omega) hJ hsub
    ·
      by_cases h : R < 474
      · exact erdos1011PriceN41S10A6L7EdgeRange472 (by omega) hJ hsub
      ·
        by_cases h : R < 475
        · exact erdos1011PriceN41S10A6L7EdgeRange474 (by omega) hJ hsub
        ·
          by_cases h : R < 476
          · exact erdos1011PriceN41S10A6L7EdgeRange475 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange476 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_19

end ProofLab.Erdos1011N41
