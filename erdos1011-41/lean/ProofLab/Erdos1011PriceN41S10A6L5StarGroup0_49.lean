import ProofLab.Erdos1011PriceN41S10A6L5StarRange789
import ProofLab.Erdos1011PriceN41S10A6L5StarRange792
import ProofLab.Erdos1011PriceN41S10A6L5StarRange795
import ProofLab.Erdos1011PriceN41S10A6L5StarRange797
import ProofLab.Erdos1011PriceN41S10A6L5StarRange799
import ProofLab.Erdos1011PriceN41S10A6L5StarRange803

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_49 {R J : Nat}
    (hR : 789 ≤ R ∧ R < 806) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 792
  · exact erdos1011PriceN41S10A6L5StarRange789 (by omega) hJ hsub
  ·
    by_cases h : R < 795
    · exact erdos1011PriceN41S10A6L5StarRange792 (by omega) hJ hsub
    ·
      by_cases h : R < 797
      · exact erdos1011PriceN41S10A6L5StarRange795 (by omega) hJ hsub
      ·
        by_cases h : R < 799
        · exact erdos1011PriceN41S10A6L5StarRange797 (by omega) hJ hsub
        ·
          by_cases h : R < 803
          · exact erdos1011PriceN41S10A6L5StarRange799 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange803 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_49

end ProofLab.Erdos1011N41
