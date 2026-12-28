import ProofLab.Erdos1011PriceN41S10A6L5StarRange197
import ProofLab.Erdos1011PriceN41S10A6L5StarRange202
import ProofLab.Erdos1011PriceN41S10A6L5StarRange206
import ProofLab.Erdos1011PriceN41S10A6L5StarRange210
import ProofLab.Erdos1011PriceN41S10A6L5StarRange214
import ProofLab.Erdos1011PriceN41S10A6L5StarRange217

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_5 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 202
  · exact erdos1011PriceN41S10A6L5StarRange197 (by omega) hJ hsub
  ·
    by_cases h : R < 206
    · exact erdos1011PriceN41S10A6L5StarRange202 (by omega) hJ hsub
    ·
      by_cases h : R < 210
      · exact erdos1011PriceN41S10A6L5StarRange206 (by omega) hJ hsub
      ·
        by_cases h : R < 214
        · exact erdos1011PriceN41S10A6L5StarRange210 (by omega) hJ hsub
        ·
          by_cases h : R < 217
          · exact erdos1011PriceN41S10A6L5StarRange214 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange217 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_5

end ProofLab.Erdos1011N41
