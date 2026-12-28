import ProofLab.Erdos1011PriceN41S10A6L5StarRange1013J0
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1013J1
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1013J2

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarRange1013 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 421
  · exact erdos1011PriceN41S10A6L5StarRange1013J0 hR hJ (by omega) hsub
  ·
    by_cases hj : J < 852
    · exact erdos1011PriceN41S10A6L5StarRange1013J1 hR hJ (by omega) hsub
    ·
      exact erdos1011PriceN41S10A6L5StarRange1013J2 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A6L5StarRange1013

end ProofLab.Erdos1011N41
