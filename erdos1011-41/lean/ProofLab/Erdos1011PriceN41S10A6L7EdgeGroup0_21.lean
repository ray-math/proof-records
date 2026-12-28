import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange487
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange489
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange490
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange491
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange492
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange493

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_21 {R J : Nat}
    (hR : 487 ≤ R ∧ R < 494) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 489
  · exact erdos1011PriceN41S10A6L7EdgeRange487 (by omega) hJ hsub
  ·
    by_cases h : R < 490
    · exact erdos1011PriceN41S10A6L7EdgeRange489 (by omega) hJ hsub
    ·
      by_cases h : R < 491
      · exact erdos1011PriceN41S10A6L7EdgeRange490 (by omega) hJ hsub
      ·
        by_cases h : R < 492
        · exact erdos1011PriceN41S10A6L7EdgeRange491 (by omega) hJ hsub
        ·
          by_cases h : R < 493
          · exact erdos1011PriceN41S10A6L7EdgeRange492 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange493 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_21

end ProofLab.Erdos1011N41
