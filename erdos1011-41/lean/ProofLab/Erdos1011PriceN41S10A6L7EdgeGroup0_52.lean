import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange883
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange884
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange885
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange886
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange887
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange888

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_52 {R J : Nat}
    (hR : 883 ≤ R ∧ R < 889) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 884
  · exact erdos1011PriceN41S10A6L7EdgeRange883 (by omega) hJ hsub
  ·
    by_cases h : R < 885
    · exact erdos1011PriceN41S10A6L7EdgeRange884 (by omega) hJ hsub
    ·
      by_cases h : R < 886
      · exact erdos1011PriceN41S10A6L7EdgeRange885 (by omega) hJ hsub
      ·
        by_cases h : R < 887
        · exact erdos1011PriceN41S10A6L7EdgeRange886 (by omega) hJ hsub
        ·
          by_cases h : R < 888
          · exact erdos1011PriceN41S10A6L7EdgeRange887 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange888 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_52

end ProofLab.Erdos1011N41
