import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange165
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange170
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange174
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange179
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange183
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange187

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_3 {R J : Nat}
    (hR : 165 ≤ R ∧ R < 190) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 170
  · exact erdos1011PriceN41S10A6L7EdgeRange165 (by omega) hJ hsub
  ·
    by_cases h : R < 174
    · exact erdos1011PriceN41S10A6L7EdgeRange170 (by omega) hJ hsub
    ·
      by_cases h : R < 179
      · exact erdos1011PriceN41S10A6L7EdgeRange174 (by omega) hJ hsub
      ·
        by_cases h : R < 183
        · exact erdos1011PriceN41S10A6L7EdgeRange179 (by omega) hJ hsub
        ·
          by_cases h : R < 187
          · exact erdos1011PriceN41S10A6L7EdgeRange183 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange187 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_3

end ProofLab.Erdos1011N41
