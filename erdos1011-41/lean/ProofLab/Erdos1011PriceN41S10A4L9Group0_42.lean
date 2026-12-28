import ProofLab.Erdos1011PriceN41S10A4L9Range863
import ProofLab.Erdos1011PriceN41S10A4L9Range864
import ProofLab.Erdos1011PriceN41S10A4L9Range868
import ProofLab.Erdos1011PriceN41S10A4L9Range870
import ProofLab.Erdos1011PriceN41S10A4L9Range871
import ProofLab.Erdos1011PriceN41S10A4L9Range873

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_42 {R J : Nat}
    (hR : 863 ≤ R ∧ R < 875) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 864
  · exact erdos1011PriceN41S10A4L9Range863 (by omega) hJ hsub
  ·
    by_cases h : R < 868
    · exact erdos1011PriceN41S10A4L9Range864 (by omega) hJ hsub
    ·
      by_cases h : R < 870
      · exact erdos1011PriceN41S10A4L9Range868 (by omega) hJ hsub
      ·
        by_cases h : R < 871
        · exact erdos1011PriceN41S10A4L9Range870 (by omega) hJ hsub
        ·
          by_cases h : R < 873
          · exact erdos1011PriceN41S10A4L9Range871 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range873 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_42

end ProofLab.Erdos1011N41
