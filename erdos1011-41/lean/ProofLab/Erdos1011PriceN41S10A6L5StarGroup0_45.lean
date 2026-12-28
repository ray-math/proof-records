import ProofLab.Erdos1011PriceN41S10A6L5StarRange747
import ProofLab.Erdos1011PriceN41S10A6L5StarRange748
import ProofLab.Erdos1011PriceN41S10A6L5StarRange749
import ProofLab.Erdos1011PriceN41S10A6L5StarRange750
import ProofLab.Erdos1011PriceN41S10A6L5StarRange751
import ProofLab.Erdos1011PriceN41S10A6L5StarRange752

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_45 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 754) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 748
  · exact erdos1011PriceN41S10A6L5StarRange747 (by omega) hJ hsub
  ·
    by_cases h : R < 749
    · exact erdos1011PriceN41S10A6L5StarRange748 (by omega) hJ hsub
    ·
      by_cases h : R < 750
      · exact erdos1011PriceN41S10A6L5StarRange749 (by omega) hJ hsub
      ·
        by_cases h : R < 751
        · exact erdos1011PriceN41S10A6L5StarRange750 (by omega) hJ hsub
        ·
          by_cases h : R < 752
          · exact erdos1011PriceN41S10A6L5StarRange751 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange752 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_45

end ProofLab.Erdos1011N41
