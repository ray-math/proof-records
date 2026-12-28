import ProofLab.Erdos1011PriceN41S10A6L5StarRange471
import ProofLab.Erdos1011PriceN41S10A6L5StarRange472
import ProofLab.Erdos1011PriceN41S10A6L5StarRange474
import ProofLab.Erdos1011PriceN41S10A6L5StarRange475
import ProofLab.Erdos1011PriceN41S10A6L5StarRange476
import ProofLab.Erdos1011PriceN41S10A6L5StarRange477

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_23 {R J : Nat}
    (hR : 471 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 472
  · exact erdos1011PriceN41S10A6L5StarRange471 (by omega) hJ hsub
  ·
    by_cases h : R < 474
    · exact erdos1011PriceN41S10A6L5StarRange472 (by omega) hJ hsub
    ·
      by_cases h : R < 475
      · exact erdos1011PriceN41S10A6L5StarRange474 (by omega) hJ hsub
      ·
        by_cases h : R < 476
        · exact erdos1011PriceN41S10A6L5StarRange475 (by omega) hJ hsub
        ·
          by_cases h : R < 477
          · exact erdos1011PriceN41S10A6L5StarRange476 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange477 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_23

end ProofLab.Erdos1011N41
