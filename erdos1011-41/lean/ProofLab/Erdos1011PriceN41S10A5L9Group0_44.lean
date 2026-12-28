import ProofLab.Erdos1011PriceN41S10A5L9Range878
import ProofLab.Erdos1011PriceN41S10A5L9Range879
import ProofLab.Erdos1011PriceN41S10A5L9Range880
import ProofLab.Erdos1011PriceN41S10A5L9Range882
import ProofLab.Erdos1011PriceN41S10A5L9Range883
import ProofLab.Erdos1011PriceN41S10A5L9Range884

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_44 {R J : Nat}
    (hR : 878 ≤ R ∧ R < 885) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 879
  · exact erdos1011PriceN41S10A5L9Range878 (by omega) hJ hsub
  ·
    by_cases h : R < 880
    · exact erdos1011PriceN41S10A5L9Range879 (by omega) hJ hsub
    ·
      by_cases h : R < 882
      · exact erdos1011PriceN41S10A5L9Range880 (by omega) hJ hsub
      ·
        by_cases h : R < 883
        · exact erdos1011PriceN41S10A5L9Range882 (by omega) hJ hsub
        ·
          by_cases h : R < 884
          · exact erdos1011PriceN41S10A5L9Range883 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range884 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_44

end ProofLab.Erdos1011N41
