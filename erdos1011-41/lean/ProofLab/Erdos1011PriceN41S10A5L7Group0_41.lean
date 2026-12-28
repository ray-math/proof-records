import ProofLab.Erdos1011PriceN41S10A5L7Range761
import ProofLab.Erdos1011PriceN41S10A5L7Range762
import ProofLab.Erdos1011PriceN41S10A5L7Range763
import ProofLab.Erdos1011PriceN41S10A5L7Range764
import ProofLab.Erdos1011PriceN41S10A5L7Range765
import ProofLab.Erdos1011PriceN41S10A5L7Range766

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_41 {R J : Nat}
    (hR : 761 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 762
  · exact erdos1011PriceN41S10A5L7Range761 (by omega) hJ hsub
  ·
    by_cases h : R < 763
    · exact erdos1011PriceN41S10A5L7Range762 (by omega) hJ hsub
    ·
      by_cases h : R < 764
      · exact erdos1011PriceN41S10A5L7Range763 (by omega) hJ hsub
      ·
        by_cases h : R < 765
        · exact erdos1011PriceN41S10A5L7Range764 (by omega) hJ hsub
        ·
          by_cases h : R < 766
          · exact erdos1011PriceN41S10A5L7Range765 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range766 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_41

end ProofLab.Erdos1011N41
