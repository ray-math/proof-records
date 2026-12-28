import ProofLab.Erdos1011PriceN41S10A6L5StarRange862
import ProofLab.Erdos1011PriceN41S10A6L5StarRange863
import ProofLab.Erdos1011PriceN41S10A6L5StarRange864
import ProofLab.Erdos1011PriceN41S10A6L5StarRange867
import ProofLab.Erdos1011PriceN41S10A6L5StarRange869
import ProofLab.Erdos1011PriceN41S10A6L5StarRange870

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_56 {R J : Nat}
    (hR : 862 ≤ R ∧ R < 871) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 863
  · exact erdos1011PriceN41S10A6L5StarRange862 (by omega) hJ hsub
  ·
    by_cases h : R < 864
    · exact erdos1011PriceN41S10A6L5StarRange863 (by omega) hJ hsub
    ·
      by_cases h : R < 867
      · exact erdos1011PriceN41S10A6L5StarRange864 (by omega) hJ hsub
      ·
        by_cases h : R < 869
        · exact erdos1011PriceN41S10A6L5StarRange867 (by omega) hJ hsub
        ·
          by_cases h : R < 870
          · exact erdos1011PriceN41S10A6L5StarRange869 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange870 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_56

end ProofLab.Erdos1011N41
