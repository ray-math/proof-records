import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_12
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_13
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_14
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_15
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_16
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_17

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup1_2 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 422) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 351
  · exact erdos1011PriceN41S10A6L5StarGroup0_12 (by omega) hJ hsub
  ·
    by_cases h : R < 366
    · exact erdos1011PriceN41S10A6L5StarGroup0_13 (by omega) hJ hsub
    ·
      by_cases h : R < 375
      · exact erdos1011PriceN41S10A6L5StarGroup0_14 (by omega) hJ hsub
      ·
        by_cases h : R < 382
        · exact erdos1011PriceN41S10A6L5StarGroup0_15 (by omega) hJ hsub
        ·
          by_cases h : R < 405
          · exact erdos1011PriceN41S10A6L5StarGroup0_16 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarGroup0_17 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup1_2

end ProofLab.Erdos1011N41
