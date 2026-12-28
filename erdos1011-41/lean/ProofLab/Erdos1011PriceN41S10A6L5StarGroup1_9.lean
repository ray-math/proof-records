import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_54
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_55
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_56
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_57
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_58
import ProofLab.Erdos1011PriceN41S10A6L5StarGroup0_59

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup1_9 {R J : Nat}
    (hR : 846 ≤ R ∧ R < 890) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 855
  · exact erdos1011PriceN41S10A6L5StarGroup0_54 (by omega) hJ hsub
  ·
    by_cases h : R < 862
    · exact erdos1011PriceN41S10A6L5StarGroup0_55 (by omega) hJ hsub
    ·
      by_cases h : R < 871
      · exact erdos1011PriceN41S10A6L5StarGroup0_56 (by omega) hJ hsub
      ·
        by_cases h : R < 877
        · exact erdos1011PriceN41S10A6L5StarGroup0_57 (by omega) hJ hsub
        ·
          by_cases h : R < 884
          · exact erdos1011PriceN41S10A6L5StarGroup0_58 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarGroup0_59 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup1_9

end ProofLab.Erdos1011N41
