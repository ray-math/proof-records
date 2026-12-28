import ProofLab.Erdos1011PriceN41FreshS8L5Range255J0
import ProofLab.Erdos1011PriceN41FreshS8L5Range255J1
import ProofLab.Erdos1011PriceN41FreshS8L5Range255J2

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Range255 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hjlt : J < 256 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 112
  · exact erdos1011PriceN41FreshS8L5Range255J0 hR hJ (by omega) hsub
  ·
    by_cases hj : J < 229
    · exact erdos1011PriceN41FreshS8L5Range255J1 hR hJ (by omega) hsub
    ·
      exact erdos1011PriceN41FreshS8L5Range255J2 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41FreshS8L5Range255

end ProofLab.Erdos1011N41
