import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange175
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange179
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange183
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange186
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange189
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange191

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_4 {R J : Nat}
    (hR : 175 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 179
  · exact erdos1011PriceN41S10A7L5EdgeRange175 (by omega) hJ hsub
  ·
    by_cases h : R < 183
    · exact erdos1011PriceN41S10A7L5EdgeRange179 (by omega) hJ hsub
    ·
      by_cases h : R < 186
      · exact erdos1011PriceN41S10A7L5EdgeRange183 (by omega) hJ hsub
      ·
        by_cases h : R < 189
        · exact erdos1011PriceN41S10A7L5EdgeRange186 (by omega) hJ hsub
        ·
          by_cases h : R < 191
          · exact erdos1011PriceN41S10A7L5EdgeRange189 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange191 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_4

end ProofLab.Erdos1011N41
