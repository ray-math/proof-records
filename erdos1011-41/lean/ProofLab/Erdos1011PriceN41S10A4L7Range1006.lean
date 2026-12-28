import ProofLab.Erdos1011PriceN41S10A4L7Range1006J0
import ProofLab.Erdos1011PriceN41S10A4L7Range1006J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Range1006 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 680
  · exact erdos1011PriceN41S10A4L7Range1006J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41S10A4L7Range1006J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A4L7Range1006

end ProofLab.Erdos1011N41
