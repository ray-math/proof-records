import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange969
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange970
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange971
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange972
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange973
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange974

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_70 {R J : Nat}
    (hR : 969 ≤ R ∧ R < 975) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 970
  · exact erdos1011PriceN41S10A7L5EdgeRange969 (by omega) hJ hsub
  ·
    by_cases h : R < 971
    · exact erdos1011PriceN41S10A7L5EdgeRange970 (by omega) hJ hsub
    ·
      by_cases h : R < 972
      · exact erdos1011PriceN41S10A7L5EdgeRange971 (by omega) hJ hsub
      ·
        by_cases h : R < 973
        · exact erdos1011PriceN41S10A7L5EdgeRange972 (by omega) hJ hsub
        ·
          by_cases h : R < 974
          · exact erdos1011PriceN41S10A7L5EdgeRange973 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange974 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_70

end ProofLab.Erdos1011N41
