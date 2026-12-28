import ProofLab.Erdos1011PriceN41FreshS8L5Range223J0
import ProofLab.Erdos1011PriceN41FreshS8L5Range223J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Range223 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 224) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hjlt : J < 256 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 208
  · exact erdos1011PriceN41FreshS8L5Range223J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41FreshS8L5Range223J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41FreshS8L5Range223

end ProofLab.Erdos1011N41
