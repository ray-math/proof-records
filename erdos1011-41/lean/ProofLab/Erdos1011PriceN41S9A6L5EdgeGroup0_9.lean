import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange252
import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange253
import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange254
import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange255
import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange256
import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange270

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S9A6L5EdgeGroup0_9 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S9A6L5EdgeBad) := by
  by_cases h : R < 253
  · exact erdos1011PriceN41S9A6L5EdgeRange252 (by omega) hJ hsub
  ·
    by_cases h : R < 254
    · exact erdos1011PriceN41S9A6L5EdgeRange253 (by omega) hJ hsub
    ·
      by_cases h : R < 255
      · exact erdos1011PriceN41S9A6L5EdgeRange254 (by omega) hJ hsub
      ·
        by_cases h : R < 256
        · exact erdos1011PriceN41S9A6L5EdgeRange255 (by omega) hJ hsub
        ·
          by_cases h : R < 270
          · exact erdos1011PriceN41S9A6L5EdgeRange256 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S9A6L5EdgeRange270 (by omega) hJ hsub

#print axioms erdos1011PriceN41S9A6L5EdgeGroup0_9

end ProofLab.Erdos1011N41
