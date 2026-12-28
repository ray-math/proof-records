import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_0
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_1
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_2
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_3
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_4
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_5

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup1_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 73
  · exact erdos1011PriceN41S10A7L5EdgeGroup0_0 (by omega) hJ hsub
  ·
    by_cases h : R < 113
    · exact erdos1011PriceN41S10A7L5EdgeGroup0_1 (by omega) hJ hsub
    ·
      by_cases h : R < 136
      · exact erdos1011PriceN41S10A7L5EdgeGroup0_2 (by omega) hJ hsub
      ·
        by_cases h : R < 175
        · exact erdos1011PriceN41S10A7L5EdgeGroup0_3 (by omega) hJ hsub
        ·
          by_cases h : R < 197
          · exact erdos1011PriceN41S10A7L5EdgeGroup0_4 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeGroup0_5 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup1_0

end ProofLab.Erdos1011N41
