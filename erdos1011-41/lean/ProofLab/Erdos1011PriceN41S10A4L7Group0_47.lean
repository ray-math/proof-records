import ProofLab.Erdos1011PriceN41S10A4L7Range845
import ProofLab.Erdos1011PriceN41S10A4L7Range847
import ProofLab.Erdos1011PriceN41S10A4L7Range849
import ProofLab.Erdos1011PriceN41S10A4L7Range851
import ProofLab.Erdos1011PriceN41S10A4L7Range853
import ProofLab.Erdos1011PriceN41S10A4L7Range854

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_47 {R J : Nat}
    (hR : 845 ≤ R ∧ R < 855) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 847
  · exact erdos1011PriceN41S10A4L7Range845 (by omega) hJ hsub
  ·
    by_cases h : R < 849
    · exact erdos1011PriceN41S10A4L7Range847 (by omega) hJ hsub
    ·
      by_cases h : R < 851
      · exact erdos1011PriceN41S10A4L7Range849 (by omega) hJ hsub
      ·
        by_cases h : R < 853
        · exact erdos1011PriceN41S10A4L7Range851 (by omega) hJ hsub
        ·
          by_cases h : R < 854
          · exact erdos1011PriceN41S10A4L7Range853 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range854 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_47

end ProofLab.Erdos1011N41
