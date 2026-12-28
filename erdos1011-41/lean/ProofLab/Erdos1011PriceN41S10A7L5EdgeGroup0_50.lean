import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange806
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange809
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange811
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange813
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange814
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange815

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_50 {R J : Nat}
    (hR : 806 ≤ R ∧ R < 817) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 809
  · exact erdos1011PriceN41S10A7L5EdgeRange806 (by omega) hJ hsub
  ·
    by_cases h : R < 811
    · exact erdos1011PriceN41S10A7L5EdgeRange809 (by omega) hJ hsub
    ·
      by_cases h : R < 813
      · exact erdos1011PriceN41S10A7L5EdgeRange811 (by omega) hJ hsub
      ·
        by_cases h : R < 814
        · exact erdos1011PriceN41S10A7L5EdgeRange813 (by omega) hJ hsub
        ·
          by_cases h : R < 815
          · exact erdos1011PriceN41S10A7L5EdgeRange814 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange815 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_50

end ProofLab.Erdos1011N41
