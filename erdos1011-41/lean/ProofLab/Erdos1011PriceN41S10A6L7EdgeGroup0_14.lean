import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange413
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange415
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange418
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange421
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange423
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange425

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_14 {R J : Nat}
    (hR : 413 ≤ R ∧ R < 427) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 415
  · exact erdos1011PriceN41S10A6L7EdgeRange413 (by omega) hJ hsub
  ·
    by_cases h : R < 418
    · exact erdos1011PriceN41S10A6L7EdgeRange415 (by omega) hJ hsub
    ·
      by_cases h : R < 421
      · exact erdos1011PriceN41S10A6L7EdgeRange418 (by omega) hJ hsub
      ·
        by_cases h : R < 423
        · exact erdos1011PriceN41S10A6L7EdgeRange421 (by omega) hJ hsub
        ·
          by_cases h : R < 425
          · exact erdos1011PriceN41S10A6L7EdgeRange423 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange425 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_14

end ProofLab.Erdos1011N41
