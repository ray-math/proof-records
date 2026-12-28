import ProofLab.Erdos1011PriceN41S10A6L5StarRange960
import ProofLab.Erdos1011PriceN41S10A6L5StarRange963
import ProofLab.Erdos1011PriceN41S10A6L5StarRange965
import ProofLab.Erdos1011PriceN41S10A6L5StarRange966
import ProofLab.Erdos1011PriceN41S10A6L5StarRange967
import ProofLab.Erdos1011PriceN41S10A6L5StarRange968

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_69 {R J : Nat}
    (hR : 960 ≤ R ∧ R < 969) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 963
  · exact erdos1011PriceN41S10A6L5StarRange960 (by omega) hJ hsub
  ·
    by_cases h : R < 965
    · exact erdos1011PriceN41S10A6L5StarRange963 (by omega) hJ hsub
    ·
      by_cases h : R < 966
      · exact erdos1011PriceN41S10A6L5StarRange965 (by omega) hJ hsub
      ·
        by_cases h : R < 967
        · exact erdos1011PriceN41S10A6L5StarRange966 (by omega) hJ hsub
        ·
          by_cases h : R < 968
          · exact erdos1011PriceN41S10A6L5StarRange967 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange968 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_69

end ProofLab.Erdos1011N41
