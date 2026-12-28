import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_30
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_31
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_32
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_33
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_34
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_35

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup1_5 {R J : Nat}
    (hR : 558 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 577
  · exact erdos1011PriceN41S10A7L5EdgeGroup0_30 (by omega) hJ hsub
  ·
    by_cases h : R < 603
    · exact erdos1011PriceN41S10A7L5EdgeGroup0_31 (by omega) hJ hsub
    ·
      by_cases h : R < 619
      · exact erdos1011PriceN41S10A7L5EdgeGroup0_32 (by omega) hJ hsub
      ·
        by_cases h : R < 629
        · exact erdos1011PriceN41S10A7L5EdgeGroup0_33 (by omega) hJ hsub
        ·
          by_cases h : R < 636
          · exact erdos1011PriceN41S10A7L5EdgeGroup0_34 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeGroup0_35 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup1_5

end ProofLab.Erdos1011N41
