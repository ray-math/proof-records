import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange121
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange126
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange135
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange145
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange152
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange158

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_2 {R J : Nat}
    (hR : 121 ≤ R ∧ R < 165) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 126
  · exact erdos1011PriceN41S10A6L7EdgeRange121 (by omega) hJ hsub
  ·
    by_cases h : R < 135
    · exact erdos1011PriceN41S10A6L7EdgeRange126 (by omega) hJ hsub
    ·
      by_cases h : R < 145
      · exact erdos1011PriceN41S10A6L7EdgeRange135 (by omega) hJ hsub
      ·
        by_cases h : R < 152
        · exact erdos1011PriceN41S10A6L7EdgeRange145 (by omega) hJ hsub
        ·
          by_cases h : R < 158
          · exact erdos1011PriceN41S10A6L7EdgeRange152 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange158 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_2

end ProofLab.Erdos1011N41
