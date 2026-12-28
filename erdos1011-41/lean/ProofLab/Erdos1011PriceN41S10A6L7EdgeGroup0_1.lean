import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange75
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange85
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange92
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange100
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange108
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange115

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_1 {R J : Nat}
    (hR : 75 ≤ R ∧ R < 121) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 85
  · exact erdos1011PriceN41S10A6L7EdgeRange75 (by omega) hJ hsub
  ·
    by_cases h : R < 92
    · exact erdos1011PriceN41S10A6L7EdgeRange85 (by omega) hJ hsub
    ·
      by_cases h : R < 100
      · exact erdos1011PriceN41S10A6L7EdgeRange92 (by omega) hJ hsub
      ·
        by_cases h : R < 108
        · exact erdos1011PriceN41S10A6L7EdgeRange100 (by omega) hJ hsub
        ·
          by_cases h : R < 115
          · exact erdos1011PriceN41S10A6L7EdgeRange108 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange115 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_1

end ProofLab.Erdos1011N41
