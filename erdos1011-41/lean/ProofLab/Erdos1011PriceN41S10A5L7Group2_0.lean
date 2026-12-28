import ProofLab.Erdos1011PriceN41S10A5L7Group1_0
import ProofLab.Erdos1011PriceN41S10A5L7Group1_1
import ProofLab.Erdos1011PriceN41S10A5L7Group1_2
import ProofLab.Erdos1011PriceN41S10A5L7Group1_3
import ProofLab.Erdos1011PriceN41S10A5L7Group1_4
import ProofLab.Erdos1011PriceN41S10A5L7Group1_5

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group2_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 238
  · exact erdos1011PriceN41S10A5L7Group1_0 (by omega) hJ hsub
  ·
    by_cases h : R < 377
    · exact erdos1011PriceN41S10A5L7Group1_1 (by omega) hJ hsub
    ·
      by_cases h : R < 459
      · exact erdos1011PriceN41S10A5L7Group1_2 (by omega) hJ hsub
      ·
        by_cases h : R < 507
        · exact erdos1011PriceN41S10A5L7Group1_3 (by omega) hJ hsub
        ·
          by_cases h : R < 639
          · exact erdos1011PriceN41S10A5L7Group1_4 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Group1_5 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group2_0

end ProofLab.Erdos1011N41
