import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_12
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_13
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_14
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_15
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_16
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_17

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_2 {R J : Nat}
    (hR : 377 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 393
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_12 (by omega) hJ hsub
  ·
    by_cases h : R < 413
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_13 (by omega) hJ hsub
    ·
      by_cases h : R < 427
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_14 (by omega) hJ hsub
      ·
        by_cases h : R < 437
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_15 (by omega) hJ hsub
        ·
          by_cases h : R < 445
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_16 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_17 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_2

end ProofLab.Erdos1011N41
