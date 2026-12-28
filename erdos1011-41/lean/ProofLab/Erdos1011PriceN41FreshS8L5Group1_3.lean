import ProofLab.Erdos1011PriceN41FreshS8L5Group0_18

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L5Group1_3 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  exact erdos1011PriceN41FreshS8L5Group0_18 (by omega) hJ hsub

#print axioms erdos1011PriceN41FreshS8L5Group1_3

end ProofLab.Erdos1011N41
