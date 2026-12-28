import ProofLab.Erdos1011PriceN41S10A4L5Range871
import ProofLab.Erdos1011PriceN41S10A4L5Range872
import ProofLab.Erdos1011PriceN41S10A4L5Range873
import ProofLab.Erdos1011PriceN41S10A4L5Range874
import ProofLab.Erdos1011PriceN41S10A4L5Range875
import ProofLab.Erdos1011PriceN41S10A4L5Range876

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_57 {R J : Nat}
    (hR : 871 ≤ R ∧ R < 877) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 872
  · exact erdos1011PriceN41S10A4L5Range871 (by omega) hJ hsub
  ·
    by_cases h : R < 873
    · exact erdos1011PriceN41S10A4L5Range872 (by omega) hJ hsub
    ·
      by_cases h : R < 874
      · exact erdos1011PriceN41S10A4L5Range873 (by omega) hJ hsub
      ·
        by_cases h : R < 875
        · exact erdos1011PriceN41S10A4L5Range874 (by omega) hJ hsub
        ·
          by_cases h : R < 876
          · exact erdos1011PriceN41S10A4L5Range875 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range876 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_57

end ProofLab.Erdos1011N41
