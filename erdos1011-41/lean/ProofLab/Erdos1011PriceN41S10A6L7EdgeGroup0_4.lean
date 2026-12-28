import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange190
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange194
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange202
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange206
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange211
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange215

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_4 {R J : Nat}
    (hR : 190 ≤ R ∧ R < 218) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 194
  · exact erdos1011PriceN41S10A6L7EdgeRange190 (by omega) hJ hsub
  ·
    by_cases h : R < 202
    · exact erdos1011PriceN41S10A6L7EdgeRange194 (by omega) hJ hsub
    ·
      by_cases h : R < 206
      · exact erdos1011PriceN41S10A6L7EdgeRange202 (by omega) hJ hsub
      ·
        by_cases h : R < 211
        · exact erdos1011PriceN41S10A6L7EdgeRange206 (by omega) hJ hsub
        ·
          by_cases h : R < 215
          · exact erdos1011PriceN41S10A6L7EdgeRange211 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange215 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_4

end ProofLab.Erdos1011N41
