import ProofLab.Erdos1011PriceN41S9A6L5EdgeGroup2_0

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S9A6L5Edge {R J : Nat}
    (hR : 0 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S9A6L5EdgeBad) :=
  erdos1011PriceN41S9A6L5EdgeGroup2_0 hR hJ hsub

#print axioms erdos1011PriceN41S9A6L5Edge

end ProofLab.Erdos1011N41
