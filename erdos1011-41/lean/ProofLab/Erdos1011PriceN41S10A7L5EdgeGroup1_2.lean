import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_12
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_13
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_14
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_15
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_16
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_17

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup1_2 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 422) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 351
  · exact erdos1011PriceN41S10A7L5EdgeGroup0_12 (by omega) hJ hsub
  ·
    by_cases h : R < 366
    · exact erdos1011PriceN41S10A7L5EdgeGroup0_13 (by omega) hJ hsub
    ·
      by_cases h : R < 375
      · exact erdos1011PriceN41S10A7L5EdgeGroup0_14 (by omega) hJ hsub
      ·
        by_cases h : R < 382
        · exact erdos1011PriceN41S10A7L5EdgeGroup0_15 (by omega) hJ hsub
        ·
          by_cases h : R < 405
          · exact erdos1011PriceN41S10A7L5EdgeGroup0_16 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeGroup0_17 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup1_2

end ProofLab.Erdos1011N41
