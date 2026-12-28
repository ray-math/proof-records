import ProofLab.Erdos1011PriceN41S10A6L5StarRange366
import ProofLab.Erdos1011PriceN41S10A6L5StarRange367
import ProofLab.Erdos1011PriceN41S10A6L5StarRange369
import ProofLab.Erdos1011PriceN41S10A6L5StarRange371
import ProofLab.Erdos1011PriceN41S10A6L5StarRange373
import ProofLab.Erdos1011PriceN41S10A6L5StarRange374

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_14 {R J : Nat}
    (hR : 366 ≤ R ∧ R < 375) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 367
  · exact erdos1011PriceN41S10A6L5StarRange366 (by omega) hJ hsub
  ·
    by_cases h : R < 369
    · exact erdos1011PriceN41S10A6L5StarRange367 (by omega) hJ hsub
    ·
      by_cases h : R < 371
      · exact erdos1011PriceN41S10A6L5StarRange369 (by omega) hJ hsub
      ·
        by_cases h : R < 373
        · exact erdos1011PriceN41S10A6L5StarRange371 (by omega) hJ hsub
        ·
          by_cases h : R < 374
          · exact erdos1011PriceN41S10A6L5StarRange373 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange374 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_14

end ProofLab.Erdos1011N41
