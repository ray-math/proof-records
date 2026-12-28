import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1001
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1002
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1003
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1004
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1005
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1006

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_68 {R J : Nat}
    (hR : 1001 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 1002
  · exact erdos1011PriceN41S10A6L7EdgeRange1001 (by omega) hJ hsub
  ·
    by_cases h : R < 1003
    · exact erdos1011PriceN41S10A6L7EdgeRange1002 (by omega) hJ hsub
    ·
      by_cases h : R < 1004
      · exact erdos1011PriceN41S10A6L7EdgeRange1003 (by omega) hJ hsub
      ·
        by_cases h : R < 1005
        · exact erdos1011PriceN41S10A6L7EdgeRange1004 (by omega) hJ hsub
        ·
          by_cases h : R < 1006
          · exact erdos1011PriceN41S10A6L7EdgeRange1005 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange1006 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_68

end ProofLab.Erdos1011N41
