import ProofLab.Erdos1011PriceN41S10A5L7Range526
import ProofLab.Erdos1011PriceN41S10A5L7Range534
import ProofLab.Erdos1011PriceN41S10A5L7Range540
import ProofLab.Erdos1011PriceN41S10A5L7Range546
import ProofLab.Erdos1011PriceN41S10A5L7Range553
import ProofLab.Erdos1011PriceN41S10A5L7Range557

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_25 {R J : Nat}
    (hR : 526 ≤ R ∧ R < 561) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 534
  · exact erdos1011PriceN41S10A5L7Range526 (by omega) hJ hsub
  ·
    by_cases h : R < 540
    · exact erdos1011PriceN41S10A5L7Range534 (by omega) hJ hsub
    ·
      by_cases h : R < 546
      · exact erdos1011PriceN41S10A5L7Range540 (by omega) hJ hsub
      ·
        by_cases h : R < 553
        · exact erdos1011PriceN41S10A5L7Range546 (by omega) hJ hsub
        ·
          by_cases h : R < 557
          · exact erdos1011PriceN41S10A5L7Range553 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range557 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_25

end ProofLab.Erdos1011N41
