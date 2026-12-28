import ProofLab.Erdos1011PriceN41S10A6L5StarRange405
import ProofLab.Erdos1011PriceN41S10A6L5StarRange408
import ProofLab.Erdos1011PriceN41S10A6L5StarRange411
import ProofLab.Erdos1011PriceN41S10A6L5StarRange413
import ProofLab.Erdos1011PriceN41S10A6L5StarRange415
import ProofLab.Erdos1011PriceN41S10A6L5StarRange419

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_17 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 422) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 408
  · exact erdos1011PriceN41S10A6L5StarRange405 (by omega) hJ hsub
  ·
    by_cases h : R < 411
    · exact erdos1011PriceN41S10A6L5StarRange408 (by omega) hJ hsub
    ·
      by_cases h : R < 413
      · exact erdos1011PriceN41S10A6L5StarRange411 (by omega) hJ hsub
      ·
        by_cases h : R < 415
        · exact erdos1011PriceN41S10A6L5StarRange413 (by omega) hJ hsub
        ·
          by_cases h : R < 419
          · exact erdos1011PriceN41S10A6L5StarRange415 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange419 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_17

end ProofLab.Erdos1011N41
