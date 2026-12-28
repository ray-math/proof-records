import ProofLab.Erdos1011PriceN41S10A5L7Group0_42
import ProofLab.Erdos1011PriceN41S10A5L7Group0_43
import ProofLab.Erdos1011PriceN41S10A5L7Group0_44
import ProofLab.Erdos1011PriceN41S10A5L7Group0_45
import ProofLab.Erdos1011PriceN41S10A5L7Group0_46
import ProofLab.Erdos1011PriceN41S10A5L7Group0_47

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group1_7 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 791
  · exact erdos1011PriceN41S10A5L7Group0_42 (by omega) hJ hsub
  ·
    by_cases h : R < 807
    · exact erdos1011PriceN41S10A5L7Group0_43 (by omega) hJ hsub
    ·
      by_cases h : R < 817
      · exact erdos1011PriceN41S10A5L7Group0_44 (by omega) hJ hsub
      ·
        by_cases h : R < 827
        · exact erdos1011PriceN41S10A5L7Group0_45 (by omega) hJ hsub
        ·
          by_cases h : R < 837
          · exact erdos1011PriceN41S10A5L7Group0_46 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Group0_47 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group1_7

end ProofLab.Erdos1011N41
