import ProofLab.Erdos1011PriceN41S10A5L7Range947
import ProofLab.Erdos1011PriceN41S10A5L7Range948
import ProofLab.Erdos1011PriceN41S10A5L7Range949
import ProofLab.Erdos1011PriceN41S10A5L7Range950
import ProofLab.Erdos1011PriceN41S10A5L7Range951
import ProofLab.Erdos1011PriceN41S10A5L7Range952

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_60 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 953) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 948
  · exact erdos1011PriceN41S10A5L7Range947 (by omega) hJ hsub
  ·
    by_cases h : R < 949
    · exact erdos1011PriceN41S10A5L7Range948 (by omega) hJ hsub
    ·
      by_cases h : R < 950
      · exact erdos1011PriceN41S10A5L7Range949 (by omega) hJ hsub
      ·
        by_cases h : R < 951
        · exact erdos1011PriceN41S10A5L7Range950 (by omega) hJ hsub
        ·
          by_cases h : R < 952
          · exact erdos1011PriceN41S10A5L7Range951 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range952 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_60

end ProofLab.Erdos1011N41
