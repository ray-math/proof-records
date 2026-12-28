import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange245
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange246
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange247
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange248
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange250
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange251

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_8 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 246
  · exact erdos1011PriceN41S10A7L5EdgeRange245 (by omega) hJ hsub
  ·
    by_cases h : R < 247
    · exact erdos1011PriceN41S10A7L5EdgeRange246 (by omega) hJ hsub
    ·
      by_cases h : R < 248
      · exact erdos1011PriceN41S10A7L5EdgeRange247 (by omega) hJ hsub
      ·
        by_cases h : R < 250
        · exact erdos1011PriceN41S10A7L5EdgeRange248 (by omega) hJ hsub
        ·
          by_cases h : R < 251
          · exact erdos1011PriceN41S10A7L5EdgeRange250 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange251 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_8

end ProofLab.Erdos1011N41
