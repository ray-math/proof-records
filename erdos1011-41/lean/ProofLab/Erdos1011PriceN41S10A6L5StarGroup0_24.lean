import ProofLab.Erdos1011PriceN41S10A6L5StarRange478
import ProofLab.Erdos1011PriceN41S10A6L5StarRange479
import ProofLab.Erdos1011PriceN41S10A6L5StarRange480
import ProofLab.Erdos1011PriceN41S10A6L5StarRange483
import ProofLab.Erdos1011PriceN41S10A6L5StarRange485
import ProofLab.Erdos1011PriceN41S10A6L5StarRange486

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_24 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 487) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 479
  · exact erdos1011PriceN41S10A6L5StarRange478 (by omega) hJ hsub
  ·
    by_cases h : R < 480
    · exact erdos1011PriceN41S10A6L5StarRange479 (by omega) hJ hsub
    ·
      by_cases h : R < 483
      · exact erdos1011PriceN41S10A6L5StarRange480 (by omega) hJ hsub
      ·
        by_cases h : R < 485
        · exact erdos1011PriceN41S10A6L5StarRange483 (by omega) hJ hsub
        ·
          by_cases h : R < 486
          · exact erdos1011PriceN41S10A6L5StarRange485 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange486 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_24

end ProofLab.Erdos1011N41
