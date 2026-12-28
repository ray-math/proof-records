import ProofLab.Erdos1011PriceN41S10A5L7Group0_54
import ProofLab.Erdos1011PriceN41S10A5L7Group0_55
import ProofLab.Erdos1011PriceN41S10A5L7Group0_56
import ProofLab.Erdos1011PriceN41S10A5L7Group0_57
import ProofLab.Erdos1011PriceN41S10A5L7Group0_58
import ProofLab.Erdos1011PriceN41S10A5L7Group0_59

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group1_9 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 947) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 909
  · exact erdos1011PriceN41S10A5L7Group0_54 (by omega) hJ hsub
  ·
    by_cases h : R < 918
    · exact erdos1011PriceN41S10A5L7Group0_55 (by omega) hJ hsub
    ·
      by_cases h : R < 925
      · exact erdos1011PriceN41S10A5L7Group0_56 (by omega) hJ hsub
      ·
        by_cases h : R < 934
        · exact erdos1011PriceN41S10A5L7Group0_57 (by omega) hJ hsub
        ·
          by_cases h : R < 940
          · exact erdos1011PriceN41S10A5L7Group0_58 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Group0_59 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group1_9

end ProofLab.Erdos1011N41
