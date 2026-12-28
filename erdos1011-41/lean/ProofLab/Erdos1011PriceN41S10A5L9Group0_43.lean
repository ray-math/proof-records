import ProofLab.Erdos1011PriceN41S10A5L9Range871
import ProofLab.Erdos1011PriceN41S10A5L9Range873
import ProofLab.Erdos1011PriceN41S10A5L9Range874
import ProofLab.Erdos1011PriceN41S10A5L9Range875
import ProofLab.Erdos1011PriceN41S10A5L9Range876
import ProofLab.Erdos1011PriceN41S10A5L9Range877

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_43 {R J : Nat}
    (hR : 871 ≤ R ∧ R < 878) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 873
  · exact erdos1011PriceN41S10A5L9Range871 (by omega) hJ hsub
  ·
    by_cases h : R < 874
    · exact erdos1011PriceN41S10A5L9Range873 (by omega) hJ hsub
    ·
      by_cases h : R < 875
      · exact erdos1011PriceN41S10A5L9Range874 (by omega) hJ hsub
      ·
        by_cases h : R < 876
        · exact erdos1011PriceN41S10A5L9Range875 (by omega) hJ hsub
        ·
          by_cases h : R < 877
          · exact erdos1011PriceN41S10A5L9Range876 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range877 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_43

end ProofLab.Erdos1011N41
