import ProofLab.Erdos1011PriceN41S10A5L5Range375
import ProofLab.Erdos1011PriceN41S10A5L5Range376
import ProofLab.Erdos1011PriceN41S10A5L5Range378
import ProofLab.Erdos1011PriceN41S10A5L5Range379
import ProofLab.Erdos1011PriceN41S10A5L5Range380
import ProofLab.Erdos1011PriceN41S10A5L5Range381

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_15 {R J : Nat}
    (hR : 375 ≤ R ∧ R < 382) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 376
  · exact erdos1011PriceN41S10A5L5Range375 (by omega) hJ hsub
  ·
    by_cases h : R < 378
    · exact erdos1011PriceN41S10A5L5Range376 (by omega) hJ hsub
    ·
      by_cases h : R < 379
      · exact erdos1011PriceN41S10A5L5Range378 (by omega) hJ hsub
      ·
        by_cases h : R < 380
        · exact erdos1011PriceN41S10A5L5Range379 (by omega) hJ hsub
        ·
          by_cases h : R < 381
          · exact erdos1011PriceN41S10A5L5Range380 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range381 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_15

end ProofLab.Erdos1011N41
