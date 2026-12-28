import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange136
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange146
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange154
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange159
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange166
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange171

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_3 {R J : Nat}
    (hR : 136 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 146
  · exact erdos1011PriceN41S10A7L5EdgeRange136 (by omega) hJ hsub
  ·
    by_cases h : R < 154
    · exact erdos1011PriceN41S10A7L5EdgeRange146 (by omega) hJ hsub
    ·
      by_cases h : R < 159
      · exact erdos1011PriceN41S10A7L5EdgeRange154 (by omega) hJ hsub
      ·
        by_cases h : R < 166
        · exact erdos1011PriceN41S10A7L5EdgeRange159 (by omega) hJ hsub
        ·
          by_cases h : R < 171
          · exact erdos1011PriceN41S10A7L5EdgeRange166 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange171 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_3

end ProofLab.Erdos1011N41
