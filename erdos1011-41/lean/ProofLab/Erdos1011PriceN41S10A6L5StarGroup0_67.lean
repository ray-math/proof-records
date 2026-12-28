import ProofLab.Erdos1011PriceN41S10A6L5StarRange948
import ProofLab.Erdos1011PriceN41S10A6L5StarRange949
import ProofLab.Erdos1011PriceN41S10A6L5StarRange950
import ProofLab.Erdos1011PriceN41S10A6L5StarRange951
import ProofLab.Erdos1011PriceN41S10A6L5StarRange952
import ProofLab.Erdos1011PriceN41S10A6L5StarRange953

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_67 {R J : Nat}
    (hR : 948 ≤ R ∧ R < 954) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 949
  · exact erdos1011PriceN41S10A6L5StarRange948 (by omega) hJ hsub
  ·
    by_cases h : R < 950
    · exact erdos1011PriceN41S10A6L5StarRange949 (by omega) hJ hsub
    ·
      by_cases h : R < 951
      · exact erdos1011PriceN41S10A6L5StarRange950 (by omega) hJ hsub
      ·
        by_cases h : R < 952
        · exact erdos1011PriceN41S10A6L5StarRange951 (by omega) hJ hsub
        ·
          by_cases h : R < 953
          · exact erdos1011PriceN41S10A6L5StarRange952 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange953 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_67

end ProofLab.Erdos1011N41
