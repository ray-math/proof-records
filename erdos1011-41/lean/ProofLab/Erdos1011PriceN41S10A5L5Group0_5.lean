import ProofLab.Erdos1011PriceN41S10A5L5Range197
import ProofLab.Erdos1011PriceN41S10A5L5Range202
import ProofLab.Erdos1011PriceN41S10A5L5Range206
import ProofLab.Erdos1011PriceN41S10A5L5Range210
import ProofLab.Erdos1011PriceN41S10A5L5Range214
import ProofLab.Erdos1011PriceN41S10A5L5Range217

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_5 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 202
  · exact erdos1011PriceN41S10A5L5Range197 (by omega) hJ hsub
  ·
    by_cases h : R < 206
    · exact erdos1011PriceN41S10A5L5Range202 (by omega) hJ hsub
    ·
      by_cases h : R < 210
      · exact erdos1011PriceN41S10A5L5Range206 (by omega) hJ hsub
      ·
        by_cases h : R < 214
        · exact erdos1011PriceN41S10A5L5Range210 (by omega) hJ hsub
        ·
          by_cases h : R < 217
          · exact erdos1011PriceN41S10A5L5Range214 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range217 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_5

end ProofLab.Erdos1011N41
