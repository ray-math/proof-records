import ProofLab.Erdos1011PriceN41S10A5L7Group0_12
import ProofLab.Erdos1011PriceN41S10A5L7Group0_13
import ProofLab.Erdos1011PriceN41S10A5L7Group0_14
import ProofLab.Erdos1011PriceN41S10A5L7Group0_15
import ProofLab.Erdos1011PriceN41S10A5L7Group0_16
import ProofLab.Erdos1011PriceN41S10A5L7Group0_17

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group1_2 {R J : Nat}
    (hR : 377 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 393
  · exact erdos1011PriceN41S10A5L7Group0_12 (by omega) hJ hsub
  ·
    by_cases h : R < 413
    · exact erdos1011PriceN41S10A5L7Group0_13 (by omega) hJ hsub
    ·
      by_cases h : R < 427
      · exact erdos1011PriceN41S10A5L7Group0_14 (by omega) hJ hsub
      ·
        by_cases h : R < 437
        · exact erdos1011PriceN41S10A5L7Group0_15 (by omega) hJ hsub
        ·
          by_cases h : R < 445
          · exact erdos1011PriceN41S10A5L7Group0_16 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Group0_17 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group1_2

end ProofLab.Erdos1011N41
