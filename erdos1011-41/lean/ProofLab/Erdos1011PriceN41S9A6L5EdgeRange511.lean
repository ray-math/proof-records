import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange511J0
import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange511J1
import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange511J2

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S9A6L5EdgeRange511 {R J : Nat}
    (hR : 511 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S9A6L5EdgeBad) := by
  have hjlt : J < 512 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 229
  · exact erdos1011PriceN41S9A6L5EdgeRange511J0 hR hJ (by omega) hsub
  ·
    by_cases hj : J < 458
    · exact erdos1011PriceN41S9A6L5EdgeRange511J1 hR hJ (by omega) hsub
    ·
      exact erdos1011PriceN41S9A6L5EdgeRange511J2 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S9A6L5EdgeRange511

end ProofLab.Erdos1011N41
