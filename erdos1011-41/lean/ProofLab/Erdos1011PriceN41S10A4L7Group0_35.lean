import ProofLab.Erdos1011PriceN41S10A4L7Range715
import ProofLab.Erdos1011PriceN41S10A4L7Range717
import ProofLab.Erdos1011PriceN41S10A4L7Range719
import ProofLab.Erdos1011PriceN41S10A4L7Range721
import ProofLab.Erdos1011PriceN41S10A4L7Range723
import ProofLab.Erdos1011PriceN41S10A4L7Range725

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L7Group0_35 {R J : Nat}
    (hR : 715 ≤ R ∧ R < 726) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L7Bad) := by
  by_cases h : R < 717
  · exact erdos1011PriceN41S10A4L7Range715 (by omega) hJ hsub
  ·
    by_cases h : R < 719
    · exact erdos1011PriceN41S10A4L7Range717 (by omega) hJ hsub
    ·
      by_cases h : R < 721
      · exact erdos1011PriceN41S10A4L7Range719 (by omega) hJ hsub
      ·
        by_cases h : R < 723
        · exact erdos1011PriceN41S10A4L7Range721 (by omega) hJ hsub
        ·
          by_cases h : R < 725
          · exact erdos1011PriceN41S10A4L7Range723 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L7Range725 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L7Group0_35

end ProofLab.Erdos1011N41
