import ProofLab.Erdos1011PriceN41S10A6L5StarRange245
import ProofLab.Erdos1011PriceN41S10A6L5StarRange246
import ProofLab.Erdos1011PriceN41S10A6L5StarRange247
import ProofLab.Erdos1011PriceN41S10A6L5StarRange248
import ProofLab.Erdos1011PriceN41S10A6L5StarRange250
import ProofLab.Erdos1011PriceN41S10A6L5StarRange251

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_8 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 246
  · exact erdos1011PriceN41S10A6L5StarRange245 (by omega) hJ hsub
  ·
    by_cases h : R < 247
    · exact erdos1011PriceN41S10A6L5StarRange246 (by omega) hJ hsub
    ·
      by_cases h : R < 248
      · exact erdos1011PriceN41S10A6L5StarRange247 (by omega) hJ hsub
      ·
        by_cases h : R < 250
        · exact erdos1011PriceN41S10A6L5StarRange248 (by omega) hJ hsub
        ·
          by_cases h : R < 251
          · exact erdos1011PriceN41S10A6L5StarRange250 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange251 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_8

end ProofLab.Erdos1011N41
