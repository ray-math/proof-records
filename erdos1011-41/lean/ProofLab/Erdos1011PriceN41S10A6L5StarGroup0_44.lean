import ProofLab.Erdos1011PriceN41S10A6L5StarRange741
import ProofLab.Erdos1011PriceN41S10A6L5StarRange742
import ProofLab.Erdos1011PriceN41S10A6L5StarRange743
import ProofLab.Erdos1011PriceN41S10A6L5StarRange744
import ProofLab.Erdos1011PriceN41S10A6L5StarRange745
import ProofLab.Erdos1011PriceN41S10A6L5StarRange746

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_44 {R J : Nat}
    (hR : 741 ≤ R ∧ R < 747) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 742
  · exact erdos1011PriceN41S10A6L5StarRange741 (by omega) hJ hsub
  ·
    by_cases h : R < 743
    · exact erdos1011PriceN41S10A6L5StarRange742 (by omega) hJ hsub
    ·
      by_cases h : R < 744
      · exact erdos1011PriceN41S10A6L5StarRange743 (by omega) hJ hsub
      ·
        by_cases h : R < 745
        · exact erdos1011PriceN41S10A6L5StarRange744 (by omega) hJ hsub
        ·
          by_cases h : R < 746
          · exact erdos1011PriceN41S10A6L5StarRange745 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange746 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_44

end ProofLab.Erdos1011N41
