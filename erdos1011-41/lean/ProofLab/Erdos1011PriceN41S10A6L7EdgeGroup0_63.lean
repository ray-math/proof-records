import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange968
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange970
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange971
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange972
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange973
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange974

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_63 {R J : Nat}
    (hR : 968 ≤ R ∧ R < 975) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 970
  · exact erdos1011PriceN41S10A6L7EdgeRange968 (by omega) hJ hsub
  ·
    by_cases h : R < 971
    · exact erdos1011PriceN41S10A6L7EdgeRange970 (by omega) hJ hsub
    ·
      by_cases h : R < 972
      · exact erdos1011PriceN41S10A6L7EdgeRange971 (by omega) hJ hsub
      ·
        by_cases h : R < 973
        · exact erdos1011PriceN41S10A6L7EdgeRange972 (by omega) hJ hsub
        ·
          by_cases h : R < 974
          · exact erdos1011PriceN41S10A6L7EdgeRange973 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange974 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_63

end ProofLab.Erdos1011N41
