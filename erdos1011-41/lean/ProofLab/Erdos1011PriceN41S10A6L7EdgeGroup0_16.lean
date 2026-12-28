import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange437
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange438
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange439
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange441
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange443
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange444

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_16 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 445) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 438
  · exact erdos1011PriceN41S10A6L7EdgeRange437 (by omega) hJ hsub
  ·
    by_cases h : R < 439
    · exact erdos1011PriceN41S10A6L7EdgeRange438 (by omega) hJ hsub
    ·
      by_cases h : R < 441
      · exact erdos1011PriceN41S10A6L7EdgeRange439 (by omega) hJ hsub
      ·
        by_cases h : R < 443
        · exact erdos1011PriceN41S10A6L7EdgeRange441 (by omega) hJ hsub
        ·
          by_cases h : R < 444
          · exact erdos1011PriceN41S10A6L7EdgeRange443 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange444 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_16

end ProofLab.Erdos1011N41
