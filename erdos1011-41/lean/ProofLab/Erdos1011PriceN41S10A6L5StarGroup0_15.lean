import ProofLab.Erdos1011PriceN41S10A6L5StarRange375
import ProofLab.Erdos1011PriceN41S10A6L5StarRange376
import ProofLab.Erdos1011PriceN41S10A6L5StarRange378
import ProofLab.Erdos1011PriceN41S10A6L5StarRange379
import ProofLab.Erdos1011PriceN41S10A6L5StarRange380
import ProofLab.Erdos1011PriceN41S10A6L5StarRange381

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_15 {R J : Nat}
    (hR : 375 ≤ R ∧ R < 382) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 376
  · exact erdos1011PriceN41S10A6L5StarRange375 (by omega) hJ hsub
  ·
    by_cases h : R < 378
    · exact erdos1011PriceN41S10A6L5StarRange376 (by omega) hJ hsub
    ·
      by_cases h : R < 379
      · exact erdos1011PriceN41S10A6L5StarRange378 (by omega) hJ hsub
      ·
        by_cases h : R < 380
        · exact erdos1011PriceN41S10A6L5StarRange379 (by omega) hJ hsub
        ·
          by_cases h : R < 381
          · exact erdos1011PriceN41S10A6L5StarRange380 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange381 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_15

end ProofLab.Erdos1011N41
