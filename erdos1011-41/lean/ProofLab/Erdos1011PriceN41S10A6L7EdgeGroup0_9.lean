import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange314
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange317
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange319
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange325
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange331
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange335

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_9 {R J : Nat}
    (hR : 314 ≤ R ∧ R < 340) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 317
  · exact erdos1011PriceN41S10A6L7EdgeRange314 (by omega) hJ hsub
  ·
    by_cases h : R < 319
    · exact erdos1011PriceN41S10A6L7EdgeRange317 (by omega) hJ hsub
    ·
      by_cases h : R < 325
      · exact erdos1011PriceN41S10A6L7EdgeRange319 (by omega) hJ hsub
      ·
        by_cases h : R < 331
        · exact erdos1011PriceN41S10A6L7EdgeRange325 (by omega) hJ hsub
        ·
          by_cases h : R < 335
          · exact erdos1011PriceN41S10A6L7EdgeRange331 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange335 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_9

end ProofLab.Erdos1011N41
