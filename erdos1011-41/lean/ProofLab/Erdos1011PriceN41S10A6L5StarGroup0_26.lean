import ProofLab.Erdos1011PriceN41S10A6L5StarRange493
import ProofLab.Erdos1011PriceN41S10A6L5StarRange494
import ProofLab.Erdos1011PriceN41S10A6L5StarRange495
import ProofLab.Erdos1011PriceN41S10A6L5StarRange496
import ProofLab.Erdos1011PriceN41S10A6L5StarRange498
import ProofLab.Erdos1011PriceN41S10A6L5StarRange499

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_26 {R J : Nat}
    (hR : 493 ≤ R ∧ R < 500) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 494
  · exact erdos1011PriceN41S10A6L5StarRange493 (by omega) hJ hsub
  ·
    by_cases h : R < 495
    · exact erdos1011PriceN41S10A6L5StarRange494 (by omega) hJ hsub
    ·
      by_cases h : R < 496
      · exact erdos1011PriceN41S10A6L5StarRange495 (by omega) hJ hsub
      ·
        by_cases h : R < 498
        · exact erdos1011PriceN41S10A6L5StarRange496 (by omega) hJ hsub
        ·
          by_cases h : R < 499
          · exact erdos1011PriceN41S10A6L5StarRange498 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange499 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_26

end ProofLab.Erdos1011N41
