import ProofLab.Erdos1011PriceN41S10A5L7Range699
import ProofLab.Erdos1011PriceN41S10A5L7Range700
import ProofLab.Erdos1011PriceN41S10A5L7Range701
import ProofLab.Erdos1011PriceN41S10A5L7Range702
import ProofLab.Erdos1011PriceN41S10A5L7Range703
import ProofLab.Erdos1011PriceN41S10A5L7Range704

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_34 {R J : Nat}
    (hR : 699 ≤ R ∧ R < 709) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 700
  · exact erdos1011PriceN41S10A5L7Range699 (by omega) hJ hsub
  ·
    by_cases h : R < 701
    · exact erdos1011PriceN41S10A5L7Range700 (by omega) hJ hsub
    ·
      by_cases h : R < 702
      · exact erdos1011PriceN41S10A5L7Range701 (by omega) hJ hsub
      ·
        by_cases h : R < 703
        · exact erdos1011PriceN41S10A5L7Range702 (by omega) hJ hsub
        ·
          by_cases h : R < 704
          · exact erdos1011PriceN41S10A5L7Range703 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range704 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_34

end ProofLab.Erdos1011N41
