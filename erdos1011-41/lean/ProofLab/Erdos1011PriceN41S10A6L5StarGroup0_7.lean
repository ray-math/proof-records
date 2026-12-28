import ProofLab.Erdos1011PriceN41S10A6L5StarRange235
import ProofLab.Erdos1011PriceN41S10A6L5StarRange237
import ProofLab.Erdos1011PriceN41S10A6L5StarRange238
import ProofLab.Erdos1011PriceN41S10A6L5StarRange239
import ProofLab.Erdos1011PriceN41S10A6L5StarRange241
import ProofLab.Erdos1011PriceN41S10A6L5StarRange243

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_7 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 245) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 237
  · exact erdos1011PriceN41S10A6L5StarRange235 (by omega) hJ hsub
  ·
    by_cases h : R < 238
    · exact erdos1011PriceN41S10A6L5StarRange237 (by omega) hJ hsub
    ·
      by_cases h : R < 239
      · exact erdos1011PriceN41S10A6L5StarRange238 (by omega) hJ hsub
      ·
        by_cases h : R < 241
        · exact erdos1011PriceN41S10A6L5StarRange239 (by omega) hJ hsub
        ·
          by_cases h : R < 243
          · exact erdos1011PriceN41S10A6L5StarRange241 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange243 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_7

end ProofLab.Erdos1011N41
