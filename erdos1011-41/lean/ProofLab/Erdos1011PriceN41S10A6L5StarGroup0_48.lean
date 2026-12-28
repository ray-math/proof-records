import ProofLab.Erdos1011PriceN41S10A6L5StarRange766
import ProofLab.Erdos1011PriceN41S10A6L5StarRange767
import ProofLab.Erdos1011PriceN41S10A6L5StarRange768
import ProofLab.Erdos1011PriceN41S10A6L5StarRange776
import ProofLab.Erdos1011PriceN41S10A6L5StarRange781
import ProofLab.Erdos1011PriceN41S10A6L5StarRange785

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_48 {R J : Nat}
    (hR : 766 ≤ R ∧ R < 789) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 767
  · exact erdos1011PriceN41S10A6L5StarRange766 (by omega) hJ hsub
  ·
    by_cases h : R < 768
    · exact erdos1011PriceN41S10A6L5StarRange767 (by omega) hJ hsub
    ·
      by_cases h : R < 776
      · exact erdos1011PriceN41S10A6L5StarRange768 (by omega) hJ hsub
      ·
        by_cases h : R < 781
        · exact erdos1011PriceN41S10A6L5StarRange776 (by omega) hJ hsub
        ·
          by_cases h : R < 785
          · exact erdos1011PriceN41S10A6L5StarRange781 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange785 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_48

end ProofLab.Erdos1011N41
