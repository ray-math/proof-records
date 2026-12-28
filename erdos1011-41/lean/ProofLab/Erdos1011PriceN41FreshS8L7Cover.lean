import ProofLab.Erdos1011PriceN41FreshS8L7Group2_0

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41FreshS8L7 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) :=
  erdos1011PriceN41FreshS8L7Group2_0 hR hJ hsub

#print axioms erdos1011PriceN41FreshS8L7

end ProofLab.Erdos1011N41
