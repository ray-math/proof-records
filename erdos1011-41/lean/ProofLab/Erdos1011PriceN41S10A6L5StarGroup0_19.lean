import ProofLab.Erdos1011PriceN41S10A6L5StarRange433
import ProofLab.Erdos1011PriceN41S10A6L5StarRange435
import ProofLab.Erdos1011PriceN41S10A6L5StarRange437
import ProofLab.Erdos1011PriceN41S10A6L5StarRange438
import ProofLab.Erdos1011PriceN41S10A6L5StarRange439
import ProofLab.Erdos1011PriceN41S10A6L5StarRange440

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_19 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 442) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 435
  · exact erdos1011PriceN41S10A6L5StarRange433 (by omega) hJ hsub
  ·
    by_cases h : R < 437
    · exact erdos1011PriceN41S10A6L5StarRange435 (by omega) hJ hsub
    ·
      by_cases h : R < 438
      · exact erdos1011PriceN41S10A6L5StarRange437 (by omega) hJ hsub
      ·
        by_cases h : R < 439
        · exact erdos1011PriceN41S10A6L5StarRange438 (by omega) hJ hsub
        ·
          by_cases h : R < 440
          · exact erdos1011PriceN41S10A6L5StarRange439 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange440 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_19

end ProofLab.Erdos1011N41
