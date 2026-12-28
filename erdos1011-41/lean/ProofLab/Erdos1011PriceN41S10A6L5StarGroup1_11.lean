import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_66
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_67
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_68
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_69
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_70
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_71

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup1_11 {R J : Nat}
    (hR : 941 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 948
  · exact erdos1011PriceN41S10A6L5StarGroup0_66 (by omega) hJ hsub
  ·
    by_cases h : R < 954
    · exact erdos1011PriceN41S10A6L5StarGroup0_67 (by omega) hJ hsub
    ·
      by_cases h : R < 960
      · exact erdos1011PriceN41S10A6L5StarGroup0_68 (by omega) hJ hsub
      ·
        by_cases h : R < 969
        · exact erdos1011PriceN41S10A6L5StarGroup0_69 (by omega) hJ hsub
        ·
          by_cases h : R < 975
          · exact erdos1011PriceN41S10A6L5StarGroup0_70 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarGroup0_71 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup1_11

end ProofLab.Erdos1011N41
