import ProofLab.Erdos1011PriceN41S10A5L5Range997J0
import ProofLab.Erdos1011PriceN41S10A5L5Range997J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Range997 {R J : Nat}
    (hR : 997 ≤ R ∧ R < 998) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 644
  · exact erdos1011PriceN41S10A5L5Range997J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41S10A5L5Range997J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A5L5Range997

end ProofLab.Erdos1011N41
