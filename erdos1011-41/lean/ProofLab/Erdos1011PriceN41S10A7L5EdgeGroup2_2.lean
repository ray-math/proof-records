import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup1_12
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup1_13

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup2_2 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 1018
  · exact erdos1011PriceN41S10A7L5EdgeGroup1_12 (by omega) hJ hsub
  ·
    exact erdos1011PriceN41S10A7L5EdgeGroup1_13 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup2_2

end ProofLab.Erdos1011N41
