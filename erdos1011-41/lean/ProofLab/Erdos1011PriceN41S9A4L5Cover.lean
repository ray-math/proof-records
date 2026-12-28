import ProofLab.Erdos1011PriceN41S9A4L5Group2_0

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S9A4L5 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S9A4L5Bad) :=
  erdos1011PriceN41S9A4L5Group2_0 hR hJ hsub

#print axioms erdos1011PriceN41S9A4L5

end ProofLab.Erdos1011N41
