import ProofLab.Erdos1011PriceN41S10A4L5Range855
import ProofLab.Erdos1011PriceN41S10A4L5Range856
import ProofLab.Erdos1011PriceN41S10A4L5Range858
import ProofLab.Erdos1011PriceN41S10A4L5Range859
import ProofLab.Erdos1011PriceN41S10A4L5Range860
import ProofLab.Erdos1011PriceN41S10A4L5Range861

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_55 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 862) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 856
  · exact erdos1011PriceN41S10A4L5Range855 (by omega) hJ hsub
  ·
    by_cases h : R < 858
    · exact erdos1011PriceN41S10A4L5Range856 (by omega) hJ hsub
    ·
      by_cases h : R < 859
      · exact erdos1011PriceN41S10A4L5Range858 (by omega) hJ hsub
      ·
        by_cases h : R < 860
        · exact erdos1011PriceN41S10A4L5Range859 (by omega) hJ hsub
        ·
          by_cases h : R < 861
          · exact erdos1011PriceN41S10A4L5Range860 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range861 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_55

end ProofLab.Erdos1011N41
