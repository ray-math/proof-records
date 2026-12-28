import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange238
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange241
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange245
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange247
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange249
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange251

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_6 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 253) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 241
  · exact erdos1011PriceN41S10A6L7EdgeRange238 (by omega) hJ hsub
  ·
    by_cases h : R < 245
    · exact erdos1011PriceN41S10A6L7EdgeRange241 (by omega) hJ hsub
    ·
      by_cases h : R < 247
      · exact erdos1011PriceN41S10A6L7EdgeRange245 (by omega) hJ hsub
      ·
        by_cases h : R < 249
        · exact erdos1011PriceN41S10A6L7EdgeRange247 (by omega) hJ hsub
        ·
          by_cases h : R < 251
          · exact erdos1011PriceN41S10A6L7EdgeRange249 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange251 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_6

end ProofLab.Erdos1011N41
