import ProofLab.Erdos1011PriceN41S10A5L7Range679
import ProofLab.Erdos1011PriceN41S10A5L7Range681
import ProofLab.Erdos1011PriceN41S10A5L7Range683
import ProofLab.Erdos1011PriceN41S10A5L7Range685
import ProofLab.Erdos1011PriceN41S10A5L7Range686
import ProofLab.Erdos1011PriceN41S10A5L7Range687

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_32 {R J : Nat}
    (hR : 679 ≤ R ∧ R < 689) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 681
  · exact erdos1011PriceN41S10A5L7Range679 (by omega) hJ hsub
  ·
    by_cases h : R < 683
    · exact erdos1011PriceN41S10A5L7Range681 (by omega) hJ hsub
    ·
      by_cases h : R < 685
      · exact erdos1011PriceN41S10A5L7Range683 (by omega) hJ hsub
      ·
        by_cases h : R < 686
        · exact erdos1011PriceN41S10A5L7Range685 (by omega) hJ hsub
        ·
          by_cases h : R < 687
          · exact erdos1011PriceN41S10A5L7Range686 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range687 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_32

end ProofLab.Erdos1011N41
