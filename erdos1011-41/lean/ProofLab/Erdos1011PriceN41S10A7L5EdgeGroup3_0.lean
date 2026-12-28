import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup2_0
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup2_1
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup2_2

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup3_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 653
  · exact erdos1011PriceN41S10A7L5EdgeGroup2_0 (by omega) hJ hsub
  ·
    by_cases h : R < 982
    · exact erdos1011PriceN41S10A7L5EdgeGroup2_1 (by omega) hJ hsub
    ·
      exact erdos1011PriceN41S10A7L5EdgeGroup2_2 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup3_0

end ProofLab.Erdos1011N41
