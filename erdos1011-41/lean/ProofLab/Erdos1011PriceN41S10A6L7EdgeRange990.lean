import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange990J0
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange990J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeRange990 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 642
  · exact erdos1011PriceN41S10A6L7EdgeRange990J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41S10A6L7EdgeRange990J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A6L7EdgeRange990

end ProofLab.Erdos1011N41
