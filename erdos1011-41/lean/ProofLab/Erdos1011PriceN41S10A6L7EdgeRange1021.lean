import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1021J0
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1021J1
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange1021J2

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeRange1021 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 456
  · exact erdos1011PriceN41S10A6L7EdgeRange1021J0 hR hJ (by omega) hsub
  ·
    by_cases hj : J < 936
    · exact erdos1011PriceN41S10A6L7EdgeRange1021J1 hR hJ (by omega) hsub
    ·
      exact erdos1011PriceN41S10A6L7EdgeRange1021J2 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A6L7EdgeRange1021

end ProofLab.Erdos1011N41
