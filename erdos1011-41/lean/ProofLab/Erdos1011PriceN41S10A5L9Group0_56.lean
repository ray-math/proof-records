import ProofLab.Erdos1011PriceN41S10A5L9Range988
import ProofLab.Erdos1011PriceN41S10A5L9Range989
import ProofLab.Erdos1011PriceN41S10A5L9Range990
import ProofLab.Erdos1011PriceN41S10A5L9Range991
import ProofLab.Erdos1011PriceN41S10A5L9Range992
import ProofLab.Erdos1011PriceN41S10A5L9Range995

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_56 {R J : Nat}
    (hR : 988 ≤ R ∧ R < 997) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 989
  · exact erdos1011PriceN41S10A5L9Range988 (by omega) hJ hsub
  ·
    by_cases h : R < 990
    · exact erdos1011PriceN41S10A5L9Range989 (by omega) hJ hsub
    ·
      by_cases h : R < 991
      · exact erdos1011PriceN41S10A5L9Range990 (by omega) hJ hsub
      ·
        by_cases h : R < 992
        · exact erdos1011PriceN41S10A5L9Range991 (by omega) hJ hsub
        ·
          by_cases h : R < 995
          · exact erdos1011PriceN41S10A5L9Range992 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range995 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_56

end ProofLab.Erdos1011N41
