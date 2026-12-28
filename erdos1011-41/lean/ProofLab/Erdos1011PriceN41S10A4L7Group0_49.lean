import ProofLab.Erdos1011PriceN41S10A4L7Range862
import ProofLab.Erdos1011PriceN41S10A4L7Range863
import ProofLab.Erdos1011PriceN41S10A4L7Range864
import ProofLab.Erdos1011PriceN41S10A4L7Range867
import ProofLab.Erdos1011PriceN41S10A4L7Range869
import ProofLab.Erdos1011PriceN41S10A4L7Range871

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_49 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 873) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 863
  · exact erdos1011PriceN41S10A4L7Range862 (by omega) hJ hsub
  ·
    by_cases h : R < 864
    · exact erdos1011PriceN41S10A4L7Range863 (by omega) hJ hsub
    ·
      by_cases h : R < 867
      · exact erdos1011PriceN41S10A4L7Range864 (by omega) hJ hsub
      ·
        by_cases h : R < 869
        · exact erdos1011PriceN41S10A4L7Range867 (by omega) hJ hsub
        ·
          by_cases h : R < 871
          · exact erdos1011PriceN41S10A4L7Range869 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range871 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_49

end ProofLab.Erdos1011N41
