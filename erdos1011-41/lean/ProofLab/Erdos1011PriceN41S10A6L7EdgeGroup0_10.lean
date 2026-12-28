import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange340
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange343
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange346
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange349
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange351
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange355

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_10 {R J : Nat}
    (hR : 340 ≤ R ∧ R < 359) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 343
  · exact erdos1011PriceN41S10A6L7EdgeRange340 (by omega) hJ hsub
  ·
    by_cases h : R < 346
    · exact erdos1011PriceN41S10A6L7EdgeRange343 (by omega) hJ hsub
    ·
      by_cases h : R < 349
      · exact erdos1011PriceN41S10A6L7EdgeRange346 (by omega) hJ hsub
      ·
        by_cases h : R < 351
        · exact erdos1011PriceN41S10A6L7EdgeRange349 (by omega) hJ hsub
        ·
          by_cases h : R < 355
          · exact erdos1011PriceN41S10A6L7EdgeRange351 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange355 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_10

end ProofLab.Erdos1011N41
