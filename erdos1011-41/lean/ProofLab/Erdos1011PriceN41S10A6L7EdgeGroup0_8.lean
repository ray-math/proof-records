import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange285
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange291
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange297
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange301
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange305
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange310

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_8 {R J : Nat}
    (hR : 285 ≤ R ∧ R < 314) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 291
  · exact erdos1011PriceN41S10A6L7EdgeRange285 (by omega) hJ hsub
  ·
    by_cases h : R < 297
    · exact erdos1011PriceN41S10A6L7EdgeRange291 (by omega) hJ hsub
    ·
      by_cases h : R < 301
      · exact erdos1011PriceN41S10A6L7EdgeRange297 (by omega) hJ hsub
      ·
        by_cases h : R < 305
        · exact erdos1011PriceN41S10A6L7EdgeRange301 (by omega) hJ hsub
        ·
          by_cases h : R < 310
          · exact erdos1011PriceN41S10A6L7EdgeRange305 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange310 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_8

end ProofLab.Erdos1011N41
