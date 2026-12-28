import ProofLab.Erdos1011PriceN41S10A5L7Range837
import ProofLab.Erdos1011PriceN41S10A5L7Range840
import ProofLab.Erdos1011PriceN41S10A5L7Range843
import ProofLab.Erdos1011PriceN41S10A5L7Range845
import ProofLab.Erdos1011PriceN41S10A5L7Range847
import ProofLab.Erdos1011PriceN41S10A5L7Range849

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_47 {R J : Nat}
    (hR : 837 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 840
  · exact erdos1011PriceN41S10A5L7Range837 (by omega) hJ hsub
  ·
    by_cases h : R < 843
    · exact erdos1011PriceN41S10A5L7Range840 (by omega) hJ hsub
    ·
      by_cases h : R < 845
      · exact erdos1011PriceN41S10A5L7Range843 (by omega) hJ hsub
      ·
        by_cases h : R < 847
        · exact erdos1011PriceN41S10A5L7Range845 (by omega) hJ hsub
        ·
          by_cases h : R < 849
          · exact erdos1011PriceN41S10A5L7Range847 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range849 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_47

end ProofLab.Erdos1011N41
