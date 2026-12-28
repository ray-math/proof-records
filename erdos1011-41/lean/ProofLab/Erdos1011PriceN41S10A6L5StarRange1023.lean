import ProofLab.Erdos1011PriceN41S10A6L5StarRange1023J0
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1023J1
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1023J2
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1023J3
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1023J4

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarRange1023 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  have hjlt : J < 1024 := (erdos1011_mem_capUniverse hJ).1
  by_cases hj : J < 229
  · exact erdos1011PriceN41S10A6L5StarRange1023J0 hR hJ (by omega) hsub
  ·
    by_cases hj : J < 458
    · exact erdos1011PriceN41S10A6L5StarRange1023J1 hR hJ (by omega) hsub
    ·
      by_cases hj : J < 692
      · exact erdos1011PriceN41S10A6L5StarRange1023J2 hR hJ (by omega) hsub
      ·
        by_cases hj : J < 930
        · exact erdos1011PriceN41S10A6L5StarRange1023J3 hR hJ (by omega) hsub
        ·
          exact erdos1011PriceN41S10A6L5StarRange1023J4 hR hJ (by omega) hsub

#print axioms erdos1011PriceN41S10A6L5StarRange1023

end ProofLab.Erdos1011N41
