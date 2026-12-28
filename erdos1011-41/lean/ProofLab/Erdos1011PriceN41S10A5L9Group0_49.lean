import ProofLab.Erdos1011PriceN41S10A5L9Range932
import ProofLab.Erdos1011PriceN41S10A5L9Range934
import ProofLab.Erdos1011PriceN41S10A5L9Range935
import ProofLab.Erdos1011PriceN41S10A5L9Range937
import ProofLab.Erdos1011PriceN41S10A5L9Range938
import ProofLab.Erdos1011PriceN41S10A5L9Range939

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_49 {R J : Nat}
    (hR : 932 ≤ R ∧ R < 940) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 934
  · exact erdos1011PriceN41S10A5L9Range932 (by omega) hJ hsub
  ·
    by_cases h : R < 935
    · exact erdos1011PriceN41S10A5L9Range934 (by omega) hJ hsub
    ·
      by_cases h : R < 937
      · exact erdos1011PriceN41S10A5L9Range935 (by omega) hJ hsub
      ·
        by_cases h : R < 938
        · exact erdos1011PriceN41S10A5L9Range937 (by omega) hJ hsub
        ·
          by_cases h : R < 939
          · exact erdos1011PriceN41S10A5L9Range938 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range939 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_49

end ProofLab.Erdos1011N41
