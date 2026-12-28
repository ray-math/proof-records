import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange0
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange16
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange32
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange46
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange55
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange62

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 73) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 16
  · exact erdos1011PriceN41S10A7L5EdgeRange0 (by omega) hJ hsub
  ·
    by_cases h : R < 32
    · exact erdos1011PriceN41S10A7L5EdgeRange16 (by omega) hJ hsub
    ·
      by_cases h : R < 46
      · exact erdos1011PriceN41S10A7L5EdgeRange32 (by omega) hJ hsub
      ·
        by_cases h : R < 55
        · exact erdos1011PriceN41S10A7L5EdgeRange46 (by omega) hJ hsub
        ·
          by_cases h : R < 62
          · exact erdos1011PriceN41S10A7L5EdgeRange55 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange62 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_0

end ProofLab.Erdos1011N41
