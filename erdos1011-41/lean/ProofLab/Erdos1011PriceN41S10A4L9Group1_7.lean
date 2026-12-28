import ProofLab.Erdos1011PriceN41S10A4L9Group0_42
import ProofLab.Erdos1011PriceN41S10A4L9Group0_43
import ProofLab.Erdos1011PriceN41S10A4L9Group0_44
import ProofLab.Erdos1011PriceN41S10A4L9Group0_45
import ProofLab.Erdos1011PriceN41S10A4L9Group0_46
import ProofLab.Erdos1011PriceN41S10A4L9Group0_47

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group1_7 {R J : Nat}
    (hR : 863 ≤ R ∧ R < 926) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 875
  · exact erdos1011PriceN41S10A4L9Group0_42 (by omega) hJ hsub
  ·
    by_cases h : R < 882
    · exact erdos1011PriceN41S10A4L9Group0_43 (by omega) hJ hsub
    ·
      by_cases h : R < 888
      · exact erdos1011PriceN41S10A4L9Group0_44 (by omega) hJ hsub
      ·
        by_cases h : R < 895
        · exact erdos1011PriceN41S10A4L9Group0_45 (by omega) hJ hsub
        ·
          by_cases h : R < 914
          · exact erdos1011PriceN41S10A4L9Group0_46 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Group0_47 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group1_7

end ProofLab.Erdos1011N41
