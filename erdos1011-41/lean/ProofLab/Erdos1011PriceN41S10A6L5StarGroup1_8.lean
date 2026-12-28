import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_48
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_49
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_50
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_51
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_52
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_53

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup1_8 {R J : Nat}
    (hR : 766 ≤ R ∧ R < 846) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 789
  · exact erdos1011PriceN41S10A6L5StarGroup0_48 (by omega) hJ hsub
  ·
    by_cases h : R < 806
    · exact erdos1011PriceN41S10A6L5StarGroup0_49 (by omega) hJ hsub
    ·
      by_cases h : R < 817
      · exact erdos1011PriceN41S10A6L5StarGroup0_50 (by omega) hJ hsub
      ·
        by_cases h : R < 826
        · exact erdos1011PriceN41S10A6L5StarGroup0_51 (by omega) hJ hsub
        ·
          by_cases h : R < 832
          · exact erdos1011PriceN41S10A6L5StarGroup0_52 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarGroup0_53 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup1_8

end ProofLab.Erdos1011N41
