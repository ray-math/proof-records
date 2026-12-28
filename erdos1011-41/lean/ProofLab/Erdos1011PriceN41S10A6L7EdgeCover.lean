import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup3_0

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7Edge {R J : Nat}
    (hR : 0 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) :=
  erdos1011PriceN41S10A6L7EdgeGroup3_0 hR hJ hsub

#print axioms erdos1011PriceN41S10A6L7Edge

end ProofLab.Erdos1011N41
