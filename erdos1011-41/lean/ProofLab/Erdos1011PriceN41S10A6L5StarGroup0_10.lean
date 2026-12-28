import ProofLab.Erdos1011PriceN41S10A6L5StarRange279
import ProofLab.Erdos1011PriceN41S10A6L5StarRange286
import ProofLab.Erdos1011PriceN41S10A6L5StarRange293
import ProofLab.Erdos1011PriceN41S10A6L5StarRange298
import ProofLab.Erdos1011PriceN41S10A6L5StarRange302
import ProofLab.Erdos1011PriceN41S10A6L5StarRange306

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_10 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 286
  · exact erdos1011PriceN41S10A6L5StarRange279 (by omega) hJ hsub
  ·
    by_cases h : R < 293
    · exact erdos1011PriceN41S10A6L5StarRange286 (by omega) hJ hsub
    ·
      by_cases h : R < 298
      · exact erdos1011PriceN41S10A6L5StarRange293 (by omega) hJ hsub
      ·
        by_cases h : R < 302
        · exact erdos1011PriceN41S10A6L5StarRange298 (by omega) hJ hsub
        ·
          by_cases h : R < 306
          · exact erdos1011PriceN41S10A6L5StarRange302 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange306 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_10

end ProofLab.Erdos1011N41
