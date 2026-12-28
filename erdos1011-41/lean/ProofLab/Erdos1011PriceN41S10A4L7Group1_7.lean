import ProofLab.Erdos1011PriceN41S10A4L7Group0_42
import ProofLab.Erdos1011PriceN41S10A4L7Group0_43
import ProofLab.Erdos1011PriceN41S10A4L7Group0_44
import ProofLab.Erdos1011PriceN41S10A4L7Group0_45
import ProofLab.Erdos1011PriceN41S10A4L7Group0_46
import ProofLab.Erdos1011PriceN41S10A4L7Group0_47

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group1_7 {R J : Nat}
    (hR : 776 ≤ R ∧ R < 855) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 797
  · exact erdos1011PriceN41S10A4L7Group0_42 (by omega) hJ hsub
  ·
    by_cases h : R < 811
    · exact erdos1011PriceN41S10A4L7Group0_43 (by omega) hJ hsub
    ·
      by_cases h : R < 821
      · exact erdos1011PriceN41S10A4L7Group0_44 (by omega) hJ hsub
      ·
        by_cases h : R < 830
        · exact erdos1011PriceN41S10A4L7Group0_45 (by omega) hJ hsub
        ·
          by_cases h : R < 845
          · exact erdos1011PriceN41S10A4L7Group0_46 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Group0_47 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group1_7

end ProofLab.Erdos1011N41
