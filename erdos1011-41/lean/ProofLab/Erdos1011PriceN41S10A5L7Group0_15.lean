import ProofLab.Erdos1011PriceN41S10A5L7Range427
import ProofLab.Erdos1011PriceN41S10A5L7Range429
import ProofLab.Erdos1011PriceN41S10A5L7Range430
import ProofLab.Erdos1011PriceN41S10A5L7Range431
import ProofLab.Erdos1011PriceN41S10A5L7Range433
import ProofLab.Erdos1011PriceN41S10A5L7Range435

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_15 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 437) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 429
  · exact erdos1011PriceN41S10A5L7Range427 (by omega) hJ hsub
  ·
    by_cases h : R < 430
    · exact erdos1011PriceN41S10A5L7Range429 (by omega) hJ hsub
    ·
      by_cases h : R < 431
      · exact erdos1011PriceN41S10A5L7Range430 (by omega) hJ hsub
      ·
        by_cases h : R < 433
        · exact erdos1011PriceN41S10A5L7Range431 (by omega) hJ hsub
        ·
          by_cases h : R < 435
          · exact erdos1011PriceN41S10A5L7Range433 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range435 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_15

end ProofLab.Erdos1011N41
