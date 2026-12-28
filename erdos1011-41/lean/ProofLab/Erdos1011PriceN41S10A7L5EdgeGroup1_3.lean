import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_18
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_19
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_20
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_21
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_22
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_23

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup1_3 {R J : Nat}
    (hR : 422 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 433
  · exact erdos1011PriceN41S10A7L5EdgeGroup0_18 (by omega) hJ hsub
  ·
    by_cases h : R < 442
    · exact erdos1011PriceN41S10A7L5EdgeGroup0_19 (by omega) hJ hsub
    ·
      by_cases h : R < 448
      · exact erdos1011PriceN41S10A7L5EdgeGroup0_20 (by omega) hJ hsub
      ·
        by_cases h : R < 462
        · exact erdos1011PriceN41S10A7L5EdgeGroup0_21 (by omega) hJ hsub
        ·
          by_cases h : R < 471
          · exact erdos1011PriceN41S10A7L5EdgeGroup0_22 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeGroup0_23 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup1_3

end ProofLab.Erdos1011N41
