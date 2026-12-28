import ProofLab.Erdos1011PriceN41S10A5L7Range867
import ProofLab.Erdos1011PriceN41S10A5L7Range869
import ProofLab.Erdos1011PriceN41S10A5L7Range871
import ProofLab.Erdos1011PriceN41S10A5L7Range873
import ProofLab.Erdos1011PriceN41S10A5L7Range874
import ProofLab.Erdos1011PriceN41S10A5L7Range875

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_50 {R J : Nat}
    (hR : 867 ≤ R ∧ R < 876) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 869
  · exact erdos1011PriceN41S10A5L7Range867 (by omega) hJ hsub
  ·
    by_cases h : R < 871
    · exact erdos1011PriceN41S10A5L7Range869 (by omega) hJ hsub
    ·
      by_cases h : R < 873
      · exact erdos1011PriceN41S10A5L7Range871 (by omega) hJ hsub
      ·
        by_cases h : R < 874
        · exact erdos1011PriceN41S10A5L7Range873 (by omega) hJ hsub
        ·
          by_cases h : R < 875
          · exact erdos1011PriceN41S10A5L7Range874 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range875 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_50

end ProofLab.Erdos1011N41
