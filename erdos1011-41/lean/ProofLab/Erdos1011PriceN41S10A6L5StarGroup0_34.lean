import ProofLab.Erdos1011PriceN41S10A6L5StarRange629
import ProofLab.Erdos1011PriceN41S10A6L5StarRange630
import ProofLab.Erdos1011PriceN41S10A6L5StarRange631
import ProofLab.Erdos1011PriceN41S10A6L5StarRange632
import ProofLab.Erdos1011PriceN41S10A6L5StarRange634
import ProofLab.Erdos1011PriceN41S10A6L5StarRange635

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_34 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 636) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 630
  · exact erdos1011PriceN41S10A6L5StarRange629 (by omega) hJ hsub
  ·
    by_cases h : R < 631
    · exact erdos1011PriceN41S10A6L5StarRange630 (by omega) hJ hsub
    ·
      by_cases h : R < 632
      · exact erdos1011PriceN41S10A6L5StarRange631 (by omega) hJ hsub
      ·
        by_cases h : R < 634
        · exact erdos1011PriceN41S10A6L5StarRange632 (by omega) hJ hsub
        ·
          by_cases h : R < 635
          · exact erdos1011PriceN41S10A6L5StarRange634 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange635 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_34

end ProofLab.Erdos1011N41
