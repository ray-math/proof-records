import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1000
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1001
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1002
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1003
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1004
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange1005

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_75 {R J : Nat}
    (hR : 1000 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 1001
  · exact erdos1011PriceN41S10A7L5EdgeRange1000 (by omega) hJ hsub
  ·
    by_cases h : R < 1002
    · exact erdos1011PriceN41S10A7L5EdgeRange1001 (by omega) hJ hsub
    ·
      by_cases h : R < 1003
      · exact erdos1011PriceN41S10A7L5EdgeRange1002 (by omega) hJ hsub
      ·
        by_cases h : R < 1004
        · exact erdos1011PriceN41S10A7L5EdgeRange1003 (by omega) hJ hsub
        ·
          by_cases h : R < 1005
          · exact erdos1011PriceN41S10A7L5EdgeRange1004 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange1005 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_75

end ProofLab.Erdos1011N41
