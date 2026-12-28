import ProofLab.Erdos1011PriceN41S10A6L5StarRange382
import ProofLab.Erdos1011PriceN41S10A6L5StarRange383
import ProofLab.Erdos1011PriceN41S10A6L5StarRange384
import ProofLab.Erdos1011PriceN41S10A6L5StarRange392
import ProofLab.Erdos1011PriceN41S10A6L5StarRange397
import ProofLab.Erdos1011PriceN41S10A6L5StarRange401

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_16 {R J : Nat}
    (hR : 382 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 383
  · exact erdos1011PriceN41S10A6L5StarRange382 (by omega) hJ hsub
  ·
    by_cases h : R < 384
    · exact erdos1011PriceN41S10A6L5StarRange383 (by omega) hJ hsub
    ·
      by_cases h : R < 392
      · exact erdos1011PriceN41S10A6L5StarRange384 (by omega) hJ hsub
      ·
        by_cases h : R < 397
        · exact erdos1011PriceN41S10A6L5StarRange392 (by omega) hJ hsub
        ·
          by_cases h : R < 401
          · exact erdos1011PriceN41S10A6L5StarRange397 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange401 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_16

end ProofLab.Erdos1011N41
