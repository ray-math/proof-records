import ProofLab.Erdos1011PriceN41S10A5L7Range587
import ProofLab.Erdos1011PriceN41S10A5L7Range591
import ProofLab.Erdos1011PriceN41S10A5L7Range596
import ProofLab.Erdos1011PriceN41S10A5L7Range599
import ProofLab.Erdos1011PriceN41S10A5L7Range602
import ProofLab.Erdos1011PriceN41S10A5L7Range605

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_27 {R J : Nat}
    (hR : 587 ≤ R ∧ R < 607) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 591
  · exact erdos1011PriceN41S10A5L7Range587 (by omega) hJ hsub
  ·
    by_cases h : R < 596
    · exact erdos1011PriceN41S10A5L7Range591 (by omega) hJ hsub
    ·
      by_cases h : R < 599
      · exact erdos1011PriceN41S10A5L7Range596 (by omega) hJ hsub
      ·
        by_cases h : R < 602
        · exact erdos1011PriceN41S10A5L7Range599 (by omega) hJ hsub
        ·
          by_cases h : R < 605
          · exact erdos1011PriceN41S10A5L7Range602 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range605 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_27

end ProofLab.Erdos1011N41
