import ProofLab.Erdos1011PriceN41S10A5L7Range607
import ProofLab.Erdos1011PriceN41S10A5L7Range611
import ProofLab.Erdos1011PriceN41S10A5L7Range615
import ProofLab.Erdos1011PriceN41S10A5L7Range619
import ProofLab.Erdos1011PriceN41S10A5L7Range622
import ProofLab.Erdos1011PriceN41S10A5L7Range625

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_28 {R J : Nat}
    (hR : 607 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 611
  · exact erdos1011PriceN41S10A5L7Range607 (by omega) hJ hsub
  ·
    by_cases h : R < 615
    · exact erdos1011PriceN41S10A5L7Range611 (by omega) hJ hsub
    ·
      by_cases h : R < 619
      · exact erdos1011PriceN41S10A5L7Range615 (by omega) hJ hsub
      ·
        by_cases h : R < 622
        · exact erdos1011PriceN41S10A5L7Range619 (by omega) hJ hsub
        ·
          by_cases h : R < 625
          · exact erdos1011PriceN41S10A5L7Range622 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range625 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_28

end ProofLab.Erdos1011N41
