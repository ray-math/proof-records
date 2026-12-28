import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange506
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange507
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange508
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange509
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange510
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange511

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_28 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 507
  · exact erdos1011PriceN41S10A7L5EdgeRange506 (by omega) hJ hsub
  ·
    by_cases h : R < 508
    · exact erdos1011PriceN41S10A7L5EdgeRange507 (by omega) hJ hsub
    ·
      by_cases h : R < 509
      · exact erdos1011PriceN41S10A7L5EdgeRange508 (by omega) hJ hsub
      ·
        by_cases h : R < 510
        · exact erdos1011PriceN41S10A7L5EdgeRange509 (by omega) hJ hsub
        ·
          by_cases h : R < 511
          · exact erdos1011PriceN41S10A7L5EdgeRange510 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange511 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_28

end ProofLab.Erdos1011N41
