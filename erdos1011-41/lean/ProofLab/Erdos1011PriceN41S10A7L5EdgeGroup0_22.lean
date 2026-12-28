import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange462
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange463
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange465
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange467
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange469
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange470

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_22 {R J : Nat}
    (hR : 462 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 463
  · exact erdos1011PriceN41S10A7L5EdgeRange462 (by omega) hJ hsub
  ·
    by_cases h : R < 465
    · exact erdos1011PriceN41S10A7L5EdgeRange463 (by omega) hJ hsub
    ·
      by_cases h : R < 467
      · exact erdos1011PriceN41S10A7L5EdgeRange465 (by omega) hJ hsub
      ·
        by_cases h : R < 469
        · exact erdos1011PriceN41S10A7L5EdgeRange467 (by omega) hJ hsub
        ·
          by_cases h : R < 470
          · exact erdos1011PriceN41S10A7L5EdgeRange469 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange470 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_22

end ProofLab.Erdos1011N41
