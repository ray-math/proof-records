import ProofLab.Erdos1011PriceN41S10A6L5StarRange982
import ProofLab.Erdos1011PriceN41S10A6L5StarRange983
import ProofLab.Erdos1011PriceN41S10A6L5StarRange984
import ProofLab.Erdos1011PriceN41S10A6L5StarRange985
import ProofLab.Erdos1011PriceN41S10A6L5StarRange986
import ProofLab.Erdos1011PriceN41S10A6L5StarRange987

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_72 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 983
  · exact erdos1011PriceN41S10A6L5StarRange982 (by omega) hJ hsub
  ·
    by_cases h : R < 984
    · exact erdos1011PriceN41S10A6L5StarRange983 (by omega) hJ hsub
    ·
      by_cases h : R < 985
      · exact erdos1011PriceN41S10A6L5StarRange984 (by omega) hJ hsub
      ·
        by_cases h : R < 986
        · exact erdos1011PriceN41S10A6L5StarRange985 (by omega) hJ hsub
        ·
          by_cases h : R < 987
          · exact erdos1011PriceN41S10A6L5StarRange986 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange987 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_72

end ProofLab.Erdos1011N41
