import ProofLab.Erdos1011PriceN41S10A4L5Range959J0
import ProofLab.Erdos1011PriceN41S10A4L5Range959J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Range959 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 424
  · exact erdos1011PriceN41S10A4L5Range959J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41S10A4L5Range959J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A4L5Range959

end ProofLab.Erdos1011N41
