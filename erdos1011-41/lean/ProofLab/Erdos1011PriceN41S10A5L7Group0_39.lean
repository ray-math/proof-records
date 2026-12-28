import ProofLab.Erdos1011PriceN41S10A5L7Range748
import ProofLab.Erdos1011PriceN41S10A5L7Range749
import ProofLab.Erdos1011PriceN41S10A5L7Range750
import ProofLab.Erdos1011PriceN41S10A5L7Range751
import ProofLab.Erdos1011PriceN41S10A5L7Range752
import ProofLab.Erdos1011PriceN41S10A5L7Range754

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_39 {R J : Nat}
    (hR : 748 ≤ R ∧ R < 755) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 749
  · exact erdos1011PriceN41S10A5L7Range748 (by omega) hJ hsub
  ·
    by_cases h : R < 750
    · exact erdos1011PriceN41S10A5L7Range749 (by omega) hJ hsub
    ·
      by_cases h : R < 751
      · exact erdos1011PriceN41S10A5L7Range750 (by omega) hJ hsub
      ·
        by_cases h : R < 752
        · exact erdos1011PriceN41S10A5L7Range751 (by omega) hJ hsub
        ·
          by_cases h : R < 754
          · exact erdos1011PriceN41S10A5L7Range752 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range754 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_39

end ProofLab.Erdos1011N41
