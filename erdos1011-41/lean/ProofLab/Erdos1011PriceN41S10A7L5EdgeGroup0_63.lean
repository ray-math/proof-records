import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange919
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange920
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange922
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange923
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange924
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange925

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_63 {R J : Nat}
    (hR : 919 ≤ R ∧ R < 926) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 920
  · exact erdos1011PriceN41S10A7L5EdgeRange919 (by omega) hJ hsub
  ·
    by_cases h : R < 922
    · exact erdos1011PriceN41S10A7L5EdgeRange920 (by omega) hJ hsub
    ·
      by_cases h : R < 923
      · exact erdos1011PriceN41S10A7L5EdgeRange922 (by omega) hJ hsub
      ·
        by_cases h : R < 924
        · exact erdos1011PriceN41S10A7L5EdgeRange923 (by omega) hJ hsub
        ·
          by_cases h : R < 925
          · exact erdos1011PriceN41S10A7L5EdgeRange924 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange925 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_63

end ProofLab.Erdos1011N41
