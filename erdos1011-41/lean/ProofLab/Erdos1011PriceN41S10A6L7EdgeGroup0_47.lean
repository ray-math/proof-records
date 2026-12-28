import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange837
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange840
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange843
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange845
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange847
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange849

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_47 {R J : Nat}
    (hR : 837 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 840
  · exact erdos1011PriceN41S10A6L7EdgeRange837 (by omega) hJ hsub
  ·
    by_cases h : R < 843
    · exact erdos1011PriceN41S10A6L7EdgeRange840 (by omega) hJ hsub
    ·
      by_cases h : R < 845
      · exact erdos1011PriceN41S10A6L7EdgeRange843 (by omega) hJ hsub
      ·
        by_cases h : R < 847
        · exact erdos1011PriceN41S10A6L7EdgeRange845 (by omega) hJ hsub
        ·
          by_cases h : R < 849
          · exact erdos1011PriceN41S10A6L7EdgeRange847 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange849 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_47

end ProofLab.Erdos1011N41
