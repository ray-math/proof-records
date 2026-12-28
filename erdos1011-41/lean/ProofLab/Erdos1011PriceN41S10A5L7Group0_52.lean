import ProofLab.Erdos1011PriceN41S10A5L7Range883
import ProofLab.Erdos1011PriceN41S10A5L7Range884
import ProofLab.Erdos1011PriceN41S10A5L7Range885
import ProofLab.Erdos1011PriceN41S10A5L7Range886
import ProofLab.Erdos1011PriceN41S10A5L7Range887
import ProofLab.Erdos1011PriceN41S10A5L7Range888

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_52 {R J : Nat}
    (hR : 883 ≤ R ∧ R < 889) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 884
  · exact erdos1011PriceN41S10A5L7Range883 (by omega) hJ hsub
  ·
    by_cases h : R < 885
    · exact erdos1011PriceN41S10A5L7Range884 (by omega) hJ hsub
    ·
      by_cases h : R < 886
      · exact erdos1011PriceN41S10A5L7Range885 (by omega) hJ hsub
      ·
        by_cases h : R < 887
        · exact erdos1011PriceN41S10A5L7Range886 (by omega) hJ hsub
        ·
          by_cases h : R < 888
          · exact erdos1011PriceN41S10A5L7Range887 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range888 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_52

end ProofLab.Erdos1011N41
