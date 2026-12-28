import ProofLab.Erdos1011PriceN41S10A5L9Range1013J0
import ProofLab.Erdos1011PriceN41S10A5L9Range1013J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Range1013 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 836
  · exact erdos1011PriceN41S10A5L9Range1013J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41S10A5L9Range1013J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A5L9Range1013

end ProofLab.Erdos1011N41
