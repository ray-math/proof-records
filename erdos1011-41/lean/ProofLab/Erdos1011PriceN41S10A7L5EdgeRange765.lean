import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange765J0
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange765J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeRange765 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 577
  · exact erdos1011PriceN41S10A7L5EdgeRange765J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41S10A7L5EdgeRange765J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A7L5EdgeRange765

end ProofLab.Erdos1011N41
