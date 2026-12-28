import ProofLab.Erdos1011PriceN41S10A6L5StarRange136
import ProofLab.Erdos1011PriceN41S10A6L5StarRange146
import ProofLab.Erdos1011PriceN41S10A6L5StarRange154
import ProofLab.Erdos1011PriceN41S10A6L5StarRange159
import ProofLab.Erdos1011PriceN41S10A6L5StarRange166
import ProofLab.Erdos1011PriceN41S10A6L5StarRange171

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_3 {R J : Nat}
    (hR : 136 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 146
  · exact erdos1011PriceN41S10A6L5StarRange136 (by omega) hJ hsub
  ·
    by_cases h : R < 154
    · exact erdos1011PriceN41S10A6L5StarRange146 (by omega) hJ hsub
    ·
      by_cases h : R < 159
      · exact erdos1011PriceN41S10A6L5StarRange154 (by omega) hJ hsub
      ·
        by_cases h : R < 166
        · exact erdos1011PriceN41S10A6L5StarRange159 (by omega) hJ hsub
        ·
          by_cases h : R < 171
          · exact erdos1011PriceN41S10A6L5StarRange166 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange171 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_3

end ProofLab.Erdos1011N41
