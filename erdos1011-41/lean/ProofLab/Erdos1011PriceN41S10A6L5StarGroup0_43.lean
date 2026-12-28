import ProofLab.Erdos1011PriceN41S10A6L5StarRange732
import ProofLab.Erdos1011PriceN41S10A6L5StarRange733
import ProofLab.Erdos1011PriceN41S10A6L5StarRange734
import ProofLab.Erdos1011PriceN41S10A6L5StarRange735
import ProofLab.Erdos1011PriceN41S10A6L5StarRange736
import ProofLab.Erdos1011PriceN41S10A6L5StarRange739

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_43 {R J : Nat}
    (hR : 732 ≤ R ∧ R < 741) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 733
  · exact erdos1011PriceN41S10A6L5StarRange732 (by omega) hJ hsub
  ·
    by_cases h : R < 734
    · exact erdos1011PriceN41S10A6L5StarRange733 (by omega) hJ hsub
    ·
      by_cases h : R < 735
      · exact erdos1011PriceN41S10A6L5StarRange734 (by omega) hJ hsub
      ·
        by_cases h : R < 736
        · exact erdos1011PriceN41S10A6L5StarRange735 (by omega) hJ hsub
        ·
          by_cases h : R < 739
          · exact erdos1011PriceN41S10A6L5StarRange736 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange739 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_43

end ProofLab.Erdos1011N41
