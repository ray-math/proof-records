import ProofLab.Erdos1011PriceN41S10A6L5StarRange252
import ProofLab.Erdos1011PriceN41S10A6L5StarRange253
import ProofLab.Erdos1011PriceN41S10A6L5StarRange254
import ProofLab.Erdos1011PriceN41S10A6L5StarRange255
import ProofLab.Erdos1011PriceN41S10A6L5StarRange256
import ProofLab.Erdos1011PriceN41S10A6L5StarRange270

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_9 {R J : Nat}
    (hR : 252 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 253
  · exact erdos1011PriceN41S10A6L5StarRange252 (by omega) hJ hsub
  ·
    by_cases h : R < 254
    · exact erdos1011PriceN41S10A6L5StarRange253 (by omega) hJ hsub
    ·
      by_cases h : R < 255
      · exact erdos1011PriceN41S10A6L5StarRange254 (by omega) hJ hsub
      ·
        by_cases h : R < 256
        · exact erdos1011PriceN41S10A6L5StarRange255 (by omega) hJ hsub
        ·
          by_cases h : R < 270
          · exact erdos1011PriceN41S10A6L5StarRange256 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange270 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_9

end ProofLab.Erdos1011N41
