import ProofLab.Erdos1011PriceN41S10A5L7Range887J0
import ProofLab.Erdos1011PriceN41S10A5L7Range887J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Range887 {R J : Nat}
    (hR : 887 ≤ R ∧ R < 888) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 848
  · exact erdos1011PriceN41S10A5L7Range887J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41S10A5L7Range887J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A5L7Range887

end ProofLab.Erdos1011N41
