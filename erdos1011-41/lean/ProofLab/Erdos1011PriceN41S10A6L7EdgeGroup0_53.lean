import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange889
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange890
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange891
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange892
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange893
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange894

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_53 {R J : Nat}
    (hR : 889 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 890
  · exact erdos1011PriceN41S10A6L7EdgeRange889 (by omega) hJ hsub
  ·
    by_cases h : R < 891
    · exact erdos1011PriceN41S10A6L7EdgeRange890 (by omega) hJ hsub
    ·
      by_cases h : R < 892
      · exact erdos1011PriceN41S10A6L7EdgeRange891 (by omega) hJ hsub
      ·
        by_cases h : R < 893
        · exact erdos1011PriceN41S10A6L7EdgeRange892 (by omega) hJ hsub
        ·
          by_cases h : R < 894
          · exact erdos1011PriceN41S10A6L7EdgeRange893 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange894 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_53

end ProofLab.Erdos1011N41
