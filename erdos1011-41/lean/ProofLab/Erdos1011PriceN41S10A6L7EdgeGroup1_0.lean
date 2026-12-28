import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_0
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_1
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_2
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_3
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_4
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_5

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 75
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_0 (by omega) hJ hsub
  ·
    by_cases h : R < 121
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_1 (by omega) hJ hsub
    ·
      by_cases h : R < 165
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_2 (by omega) hJ hsub
      ·
        by_cases h : R < 190
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_3 (by omega) hJ hsub
        ·
          by_cases h : R < 218
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_4 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_5 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_0

end ProofLab.Erdos1011N41
