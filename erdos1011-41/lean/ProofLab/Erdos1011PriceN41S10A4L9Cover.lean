import ProofLab.Erdos1011PriceN41S10A4L9Group3_0

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) :=
  erdos1011PriceN41S10A4L9Group3_0 hR hJ hsub

#print axioms erdos1011PriceN41S10A4L9

end ProofLab.Erdos1011N41
