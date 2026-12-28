import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange619
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange621
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange622
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange623
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange625
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange627

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_33 {R J : Nat}
    (hR : 619 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 621
  · exact erdos1011PriceN41S10A7L5EdgeRange619 (by omega) hJ hsub
  ·
    by_cases h : R < 622
    · exact erdos1011PriceN41S10A7L5EdgeRange621 (by omega) hJ hsub
    ·
      by_cases h : R < 623
      · exact erdos1011PriceN41S10A7L5EdgeRange622 (by omega) hJ hsub
      ·
        by_cases h : R < 625
        · exact erdos1011PriceN41S10A7L5EdgeRange623 (by omega) hJ hsub
        ·
          by_cases h : R < 627
          · exact erdos1011PriceN41S10A7L5EdgeRange625 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange627 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_33

end ProofLab.Erdos1011N41
