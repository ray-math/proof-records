import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_6
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_7
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_8
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_9
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_10
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_11

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup1_1 {R J : Nat}
    (hR : 220 ≤ R ∧ R < 333) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 235
  · exact erdos1011PriceN41S10A7L5EdgeGroup0_6 (by omega) hJ hsub
  ·
    by_cases h : R < 245
    · exact erdos1011PriceN41S10A7L5EdgeGroup0_7 (by omega) hJ hsub
    ·
      by_cases h : R < 252
      · exact erdos1011PriceN41S10A7L5EdgeGroup0_8 (by omega) hJ hsub
      ·
        by_cases h : R < 279
        · exact erdos1011PriceN41S10A7L5EdgeGroup0_9 (by omega) hJ hsub
        ·
          by_cases h : R < 310
          · exact erdos1011PriceN41S10A7L5EdgeGroup0_10 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeGroup0_11 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup1_1

end ProofLab.Erdos1011N41
