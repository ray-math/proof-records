import ProofLab.Erdos1011PriceN41S10A6L5StarRange636
import ProofLab.Erdos1011PriceN41S10A6L5StarRange637
import ProofLab.Erdos1011PriceN41S10A6L5StarRange638
import ProofLab.Erdos1011PriceN41S10A6L5StarRange639
import ProofLab.Erdos1011PriceN41S10A6L5StarRange640
import ProofLab.Erdos1011PriceN41S10A6L5StarRange648

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_35 {R J : Nat}
    (hR : 636 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 637
  · exact erdos1011PriceN41S10A6L5StarRange636 (by omega) hJ hsub
  ·
    by_cases h : R < 638
    · exact erdos1011PriceN41S10A6L5StarRange637 (by omega) hJ hsub
    ·
      by_cases h : R < 639
      · exact erdos1011PriceN41S10A6L5StarRange638 (by omega) hJ hsub
      ·
        by_cases h : R < 640
        · exact erdos1011PriceN41S10A6L5StarRange639 (by omega) hJ hsub
        ·
          by_cases h : R < 648
          · exact erdos1011PriceN41S10A6L5StarRange640 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange648 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_35

end ProofLab.Erdos1011N41
