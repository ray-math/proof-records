import ProofLab.Erdos1011PriceN41S10A6L5StarRange806
import ProofLab.Erdos1011PriceN41S10A6L5StarRange809
import ProofLab.Erdos1011PriceN41S10A6L5StarRange811
import ProofLab.Erdos1011PriceN41S10A6L5StarRange813
import ProofLab.Erdos1011PriceN41S10A6L5StarRange814
import ProofLab.Erdos1011PriceN41S10A6L5StarRange815

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_50 {R J : Nat}
    (hR : 806 ≤ R ∧ R < 817) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 809
  · exact erdos1011PriceN41S10A6L5StarRange806 (by omega) hJ hsub
  ·
    by_cases h : R < 811
    · exact erdos1011PriceN41S10A6L5StarRange809 (by omega) hJ hsub
    ·
      by_cases h : R < 813
      · exact erdos1011PriceN41S10A6L5StarRange811 (by omega) hJ hsub
      ·
        by_cases h : R < 814
        · exact erdos1011PriceN41S10A6L5StarRange813 (by omega) hJ hsub
        ·
          by_cases h : R < 815
          · exact erdos1011PriceN41S10A6L5StarRange814 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange815 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_50

end ProofLab.Erdos1011N41
