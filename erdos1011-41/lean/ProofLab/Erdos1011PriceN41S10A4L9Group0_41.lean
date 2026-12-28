import ProofLab.Erdos1011PriceN41S10A4L9Range856
import ProofLab.Erdos1011PriceN41S10A4L9Range858
import ProofLab.Erdos1011PriceN41S10A4L9Range859
import ProofLab.Erdos1011PriceN41S10A4L9Range860
import ProofLab.Erdos1011PriceN41S10A4L9Range861
import ProofLab.Erdos1011PriceN41S10A4L9Range862

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_41 {R J : Nat}
    (hR : 856 ≤ R ∧ R < 863) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 858
  · exact erdos1011PriceN41S10A4L9Range856 (by omega) hJ hsub
  ·
    by_cases h : R < 859
    · exact erdos1011PriceN41S10A4L9Range858 (by omega) hJ hsub
    ·
      by_cases h : R < 860
      · exact erdos1011PriceN41S10A4L9Range859 (by omega) hJ hsub
      ·
        by_cases h : R < 861
        · exact erdos1011PriceN41S10A4L9Range860 (by omega) hJ hsub
        ·
          by_cases h : R < 862
          · exact erdos1011PriceN41S10A4L9Range861 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range862 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_41

end ProofLab.Erdos1011N41
