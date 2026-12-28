import ProofLab.Erdos1011PriceN41S10A5L7Range731
import ProofLab.Erdos1011PriceN41S10A5L7Range732
import ProofLab.Erdos1011PriceN41S10A5L7Range733
import ProofLab.Erdos1011PriceN41S10A5L7Range734
import ProofLab.Erdos1011PriceN41S10A5L7Range735
import ProofLab.Erdos1011PriceN41S10A5L7Range736

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_37 {R J : Nat}
    (hR : 731 ≤ R ∧ R < 739) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 732
  · exact erdos1011PriceN41S10A5L7Range731 (by omega) hJ hsub
  ·
    by_cases h : R < 733
    · exact erdos1011PriceN41S10A5L7Range732 (by omega) hJ hsub
    ·
      by_cases h : R < 734
      · exact erdos1011PriceN41S10A5L7Range733 (by omega) hJ hsub
      ·
        by_cases h : R < 735
        · exact erdos1011PriceN41S10A5L7Range734 (by omega) hJ hsub
        ·
          by_cases h : R < 736
          · exact erdos1011PriceN41S10A5L7Range735 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range736 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_37

end ProofLab.Erdos1011N41
