import ProofLab.Erdos1011PriceN41S10A5L9Range947
import ProofLab.Erdos1011PriceN41S10A5L9Range948
import ProofLab.Erdos1011PriceN41S10A5L9Range949
import ProofLab.Erdos1011PriceN41S10A5L9Range950
import ProofLab.Erdos1011PriceN41S10A5L9Range951
import ProofLab.Erdos1011PriceN41S10A5L9Range952

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_51 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 954) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 948
  · exact erdos1011PriceN41S10A5L9Range947 (by omega) hJ hsub
  ·
    by_cases h : R < 949
    · exact erdos1011PriceN41S10A5L9Range948 (by omega) hJ hsub
    ·
      by_cases h : R < 950
      · exact erdos1011PriceN41S10A5L9Range949 (by omega) hJ hsub
      ·
        by_cases h : R < 951
        · exact erdos1011PriceN41S10A5L9Range950 (by omega) hJ hsub
        ·
          by_cases h : R < 952
          · exact erdos1011PriceN41S10A5L9Range951 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range952 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_51

end ProofLab.Erdos1011N41
