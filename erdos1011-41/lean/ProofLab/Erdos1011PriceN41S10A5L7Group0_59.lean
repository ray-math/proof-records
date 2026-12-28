import ProofLab.Erdos1011PriceN41S10A5L7Range940
import ProofLab.Erdos1011PriceN41S10A5L7Range941
import ProofLab.Erdos1011PriceN41S10A5L7Range942
import ProofLab.Erdos1011PriceN41S10A5L7Range943
import ProofLab.Erdos1011PriceN41S10A5L7Range944
import ProofLab.Erdos1011PriceN41S10A5L7Range946

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_59 {R J : Nat}
    (hR : 940 ≤ R ∧ R < 947) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 941
  · exact erdos1011PriceN41S10A5L7Range940 (by omega) hJ hsub
  ·
    by_cases h : R < 942
    · exact erdos1011PriceN41S10A5L7Range941 (by omega) hJ hsub
    ·
      by_cases h : R < 943
      · exact erdos1011PriceN41S10A5L7Range942 (by omega) hJ hsub
      ·
        by_cases h : R < 944
        · exact erdos1011PriceN41S10A5L7Range943 (by omega) hJ hsub
        ·
          by_cases h : R < 946
          · exact erdos1011PriceN41S10A5L7Range944 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range946 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_59

end ProofLab.Erdos1011N41
