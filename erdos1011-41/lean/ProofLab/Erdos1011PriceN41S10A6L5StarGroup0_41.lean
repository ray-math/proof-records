import ProofLab.Erdos1011PriceN41S10A6L5StarRange715
import ProofLab.Erdos1011PriceN41S10A6L5StarRange717
import ProofLab.Erdos1011PriceN41S10A6L5StarRange718
import ProofLab.Erdos1011PriceN41S10A6L5StarRange719
import ProofLab.Erdos1011PriceN41S10A6L5StarRange721
import ProofLab.Erdos1011PriceN41S10A6L5StarRange723

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_41 {R J : Nat}
    (hR : 715 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 717
  · exact erdos1011PriceN41S10A6L5StarRange715 (by omega) hJ hsub
  ·
    by_cases h : R < 718
    · exact erdos1011PriceN41S10A6L5StarRange717 (by omega) hJ hsub
    ·
      by_cases h : R < 719
      · exact erdos1011PriceN41S10A6L5StarRange718 (by omega) hJ hsub
      ·
        by_cases h : R < 721
        · exact erdos1011PriceN41S10A6L5StarRange719 (by omega) hJ hsub
        ·
          by_cases h : R < 723
          · exact erdos1011PriceN41S10A6L5StarRange721 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange723 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_41

end ProofLab.Erdos1011N41
