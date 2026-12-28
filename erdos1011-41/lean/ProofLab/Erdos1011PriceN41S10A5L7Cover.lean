import ProofLab.Erdos1011PriceN41S10A5L7Group3_0

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) :=
  erdos1011PriceN41S10A5L7Group3_0 hR hJ hsub

#print axioms erdos1011PriceN41S10A5L7

end ProofLab.Erdos1011N41
