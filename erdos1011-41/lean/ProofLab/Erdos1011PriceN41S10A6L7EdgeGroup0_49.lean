import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange859
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange860
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange861
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange862
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange863
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange864

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_49 {R J : Nat}
    (hR : 859 ≤ R ∧ R < 867) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 860
  · exact erdos1011PriceN41S10A6L7EdgeRange859 (by omega) hJ hsub
  ·
    by_cases h : R < 861
    · exact erdos1011PriceN41S10A6L7EdgeRange860 (by omega) hJ hsub
    ·
      by_cases h : R < 862
      · exact erdos1011PriceN41S10A6L7EdgeRange861 (by omega) hJ hsub
      ·
        by_cases h : R < 863
        · exact erdos1011PriceN41S10A6L7EdgeRange862 (by omega) hJ hsub
        ·
          by_cases h : R < 864
          · exact erdos1011PriceN41S10A6L7EdgeRange863 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange864 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_49

end ProofLab.Erdos1011N41
