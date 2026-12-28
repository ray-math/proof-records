import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange995
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange996
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange997
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange998
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange999
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1000

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_67 {R J : Nat}
    (hR : 995 ≤ R ∧ R < 1001) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 996
  · exact erdos1011PriceN41S10A6L7EdgeRange995 (by omega) hJ hsub
  ·
    by_cases h : R < 997
    · exact erdos1011PriceN41S10A6L7EdgeRange996 (by omega) hJ hsub
    ·
      by_cases h : R < 998
      · exact erdos1011PriceN41S10A6L7EdgeRange997 (by omega) hJ hsub
      ·
        by_cases h : R < 999
        · exact erdos1011PriceN41S10A6L7EdgeRange998 (by omega) hJ hsub
        ·
          by_cases h : R < 1000
          · exact erdos1011PriceN41S10A6L7EdgeRange999 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange1000 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_67

end ProofLab.Erdos1011N41
