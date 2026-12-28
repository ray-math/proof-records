import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange789
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange792
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange795
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange797
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange799
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange803

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_49 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 806) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 792
  · exact erdos1011PriceN41S10A7L5EdgeRange789 (by omega) hJ hsub
  ·
    by_cases h : R < 795
    · exact erdos1011PriceN41S10A7L5EdgeRange792 (by omega) hJ hsub
    ·
      by_cases h : R < 797
      · exact erdos1011PriceN41S10A7L5EdgeRange795 (by omega) hJ hsub
      ·
        by_cases h : R < 799
        · exact erdos1011PriceN41S10A7L5EdgeRange797 (by omega) hJ hsub
        ·
          by_cases h : R < 803
          · exact erdos1011PriceN41S10A7L5EdgeRange799 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange803 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_49

end ProofLab.Erdos1011N41
