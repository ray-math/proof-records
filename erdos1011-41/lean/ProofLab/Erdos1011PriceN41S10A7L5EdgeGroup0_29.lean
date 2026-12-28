import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange512
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange526
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange535
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange542
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange549
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange554

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_29 {R J : Nat}
    (hR : 512 ≤ R ∧ R < 558) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 526
  · exact erdos1011PriceN41S10A7L5EdgeRange512 (by omega) hJ hsub
  ·
    by_cases h : R < 535
    · exact erdos1011PriceN41S10A7L5EdgeRange526 (by omega) hJ hsub
    ·
      by_cases h : R < 542
      · exact erdos1011PriceN41S10A7L5EdgeRange535 (by omega) hJ hsub
      ·
        by_cases h : R < 549
        · exact erdos1011PriceN41S10A7L5EdgeRange542 (by omega) hJ hsub
        ·
          by_cases h : R < 554
          · exact erdos1011PriceN41S10A7L5EdgeRange549 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange554 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_29

end ProofLab.Erdos1011N41
