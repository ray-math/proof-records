import ProofLab.Erdos1011PriceN41S10A6L5StarRange310
import ProofLab.Erdos1011PriceN41S10A6L5StarRange313
import ProofLab.Erdos1011PriceN41S10A6L5StarRange316
import ProofLab.Erdos1011PriceN41S10A6L5StarRange318
import ProofLab.Erdos1011PriceN41S10A6L5StarRange321
import ProofLab.Erdos1011PriceN41S10A6L5StarRange328

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_11 {R J : Nat}
    (hR : 310 ≤ R ∧ R < 333) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 313
  · exact erdos1011PriceN41S10A6L5StarRange310 (by omega) hJ hsub
  ·
    by_cases h : R < 316
    · exact erdos1011PriceN41S10A6L5StarRange313 (by omega) hJ hsub
    ·
      by_cases h : R < 318
      · exact erdos1011PriceN41S10A6L5StarRange316 (by omega) hJ hsub
      ·
        by_cases h : R < 321
        · exact erdos1011PriceN41S10A6L5StarRange318 (by omega) hJ hsub
        ·
          by_cases h : R < 328
          · exact erdos1011PriceN41S10A6L5StarRange321 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange328 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_11

end ProofLab.Erdos1011N41
