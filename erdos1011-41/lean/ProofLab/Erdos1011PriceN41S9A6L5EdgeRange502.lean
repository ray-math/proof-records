import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange502J0
import ProofLab.Erdos1011PriceN41S9A6L5EdgeRange502J1

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S9A6L5EdgeRange502 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S9A6L5EdgeBad) := by
  have hjlt : J < 512 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 432
  · exact erdos1011PriceN41S9A6L5EdgeRange502J0 hR hJ (by omega) hsub
  ·
    exact erdos1011PriceN41S9A6L5EdgeRange502J1 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S9A6L5EdgeRange502

end ProofLab.Erdos1011N41
