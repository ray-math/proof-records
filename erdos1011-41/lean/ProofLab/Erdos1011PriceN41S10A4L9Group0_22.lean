import ProofLab.Erdos1011PriceN41S10A4L9Range599
import ProofLab.Erdos1011PriceN41S10A4L9Range602
import ProofLab.Erdos1011PriceN41S10A4L9Range605
import ProofLab.Erdos1011PriceN41S10A4L9Range607
import ProofLab.Erdos1011PriceN41S10A4L9Range611
import ProofLab.Erdos1011PriceN41S10A4L9Range615

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_22 {R J : Nat}
    (hR : 599 ≤ R ∧ R < 618) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 602
  · exact erdos1011PriceN41S10A4L9Range599 (by omega) hJ hsub
  ·
    by_cases h : R < 605
    · exact erdos1011PriceN41S10A4L9Range602 (by omega) hJ hsub
    ·
      by_cases h : R < 607
      · exact erdos1011PriceN41S10A4L9Range605 (by omega) hJ hsub
      ·
        by_cases h : R < 611
        · exact erdos1011PriceN41S10A4L9Range607 (by omega) hJ hsub
        ·
          by_cases h : R < 615
          · exact erdos1011PriceN41S10A4L9Range611 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range615 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_22

end ProofLab.Erdos1011N41
