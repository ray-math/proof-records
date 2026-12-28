import ProofLab.Erdos1011PriceN41S10A4L9Range888
import ProofLab.Erdos1011PriceN41S10A4L9Range890
import ProofLab.Erdos1011PriceN41S10A4L9Range891
import ProofLab.Erdos1011PriceN41S10A4L9Range892
import ProofLab.Erdos1011PriceN41S10A4L9Range893
import ProofLab.Erdos1011PriceN41S10A4L9Range894

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_45 {R J : Nat}
    (hR : 888 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 890
  · exact erdos1011PriceN41S10A4L9Range888 (by omega) hJ hsub
  ·
    by_cases h : R < 891
    · exact erdos1011PriceN41S10A4L9Range890 (by omega) hJ hsub
    ·
      by_cases h : R < 892
      · exact erdos1011PriceN41S10A4L9Range891 (by omega) hJ hsub
      ·
        by_cases h : R < 893
        · exact erdos1011PriceN41S10A4L9Range892 (by omega) hJ hsub
        ·
          by_cases h : R < 894
          · exact erdos1011PriceN41S10A4L9Range893 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range894 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_45

end ProofLab.Erdos1011N41
