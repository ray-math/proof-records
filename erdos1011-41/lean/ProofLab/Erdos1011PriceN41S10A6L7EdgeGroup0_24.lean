import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange507
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange508
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange509
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange510
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange511
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange512

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_24 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 526) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 508
  · exact erdos1011PriceN41S10A6L7EdgeRange507 (by omega) hJ hsub
  ·
    by_cases h : R < 509
    · exact erdos1011PriceN41S10A6L7EdgeRange508 (by omega) hJ hsub
    ·
      by_cases h : R < 510
      · exact erdos1011PriceN41S10A6L7EdgeRange509 (by omega) hJ hsub
      ·
        by_cases h : R < 511
        · exact erdos1011PriceN41S10A6L7EdgeRange510 (by omega) hJ hsub
        ·
          by_cases h : R < 512
          · exact erdos1011PriceN41S10A6L7EdgeRange511 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange512 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_24

end ProofLab.Erdos1011N41
