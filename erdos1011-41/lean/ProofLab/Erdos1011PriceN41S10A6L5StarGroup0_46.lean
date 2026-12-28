import ProofLab.Erdos1011PriceN41S10A6L5StarRange754
import ProofLab.Erdos1011PriceN41S10A6L5StarRange755
import ProofLab.Erdos1011PriceN41S10A6L5StarRange756
import ProofLab.Erdos1011PriceN41S10A6L5StarRange757
import ProofLab.Erdos1011PriceN41S10A6L5StarRange758
import ProofLab.Erdos1011PriceN41S10A6L5StarRange759

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_46 {R J : Nat}
    (hR : 754 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 755
  · exact erdos1011PriceN41S10A6L5StarRange754 (by omega) hJ hsub
  ·
    by_cases h : R < 756
    · exact erdos1011PriceN41S10A6L5StarRange755 (by omega) hJ hsub
    ·
      by_cases h : R < 757
      · exact erdos1011PriceN41S10A6L5StarRange756 (by omega) hJ hsub
      ·
        by_cases h : R < 758
        · exact erdos1011PriceN41S10A6L5StarRange757 (by omega) hJ hsub
        ·
          by_cases h : R < 759
          · exact erdos1011PriceN41S10A6L5StarRange758 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange759 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_46

end ProofLab.Erdos1011N41
