import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_24
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_25
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_26
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_27
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_28
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_29

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup1_4 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 558) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 487
  · exact erdos1011PriceN41S10A7L5EdgeGroup0_24 (by omega) hJ hsub
  ·
    by_cases h : R < 493
    · exact erdos1011PriceN41S10A7L5EdgeGroup0_25 (by omega) hJ hsub
    ·
      by_cases h : R < 500
      · exact erdos1011PriceN41S10A7L5EdgeGroup0_26 (by omega) hJ hsub
      ·
        by_cases h : R < 506
        · exact erdos1011PriceN41S10A7L5EdgeGroup0_27 (by omega) hJ hsub
        ·
          by_cases h : R < 512
          · exact erdos1011PriceN41S10A7L5EdgeGroup0_28 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeGroup0_29 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup1_4

end ProofLab.Erdos1011N41
