import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange940
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange941
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange942
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange943
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange944
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange946

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_59 {R J : Nat}
    (hR : 940 ≤ R ∧ R < 947) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 941
  · exact erdos1011PriceN41S10A6L7EdgeRange940 (by omega) hJ hsub
  ·
    by_cases h : R < 942
    · exact erdos1011PriceN41S10A6L7EdgeRange941 (by omega) hJ hsub
    ·
      by_cases h : R < 943
      · exact erdos1011PriceN41S10A6L7EdgeRange942 (by omega) hJ hsub
      ·
        by_cases h : R < 944
        · exact erdos1011PriceN41S10A6L7EdgeRange943 (by omega) hJ hsub
        ·
          by_cases h : R < 946
          · exact erdos1011PriceN41S10A6L7EdgeRange944 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange946 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_59

end ProofLab.Erdos1011N41
