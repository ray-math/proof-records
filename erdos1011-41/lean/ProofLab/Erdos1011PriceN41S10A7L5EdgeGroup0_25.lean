import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange487
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange488
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange489
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange490
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange491
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange492

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_25 {R J : Nat}
    (hR : 487 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 488
  · exact erdos1011PriceN41S10A7L5EdgeRange487 (by omega) hJ hsub
  ·
    by_cases h : R < 489
    · exact erdos1011PriceN41S10A7L5EdgeRange488 (by omega) hJ hsub
    ·
      by_cases h : R < 490
      · exact erdos1011PriceN41S10A7L5EdgeRange489 (by omega) hJ hsub
      ·
        by_cases h : R < 491
        · exact erdos1011PriceN41S10A7L5EdgeRange490 (by omega) hJ hsub
        ·
          by_cases h : R < 492
          · exact erdos1011PriceN41S10A7L5EdgeRange491 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange492 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_25

end ProofLab.Erdos1011N41
