import ProofLab.Erdos1011PriceN41S10A5L7Range709
import ProofLab.Erdos1011PriceN41S10A5L7Range712
import ProofLab.Erdos1011PriceN41S10A5L7Range715
import ProofLab.Erdos1011PriceN41S10A5L7Range717
import ProofLab.Erdos1011PriceN41S10A5L7Range719
import ProofLab.Erdos1011PriceN41S10A5L7Range721

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_35 {R J : Nat}
    (hR : 709 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 712
  · exact erdos1011PriceN41S10A5L7Range709 (by omega) hJ hsub
  ·
    by_cases h : R < 715
    · exact erdos1011PriceN41S10A5L7Range712 (by omega) hJ hsub
    ·
      by_cases h : R < 717
      · exact erdos1011PriceN41S10A5L7Range715 (by omega) hJ hsub
      ·
        by_cases h : R < 719
        · exact erdos1011PriceN41S10A5L7Range717 (by omega) hJ hsub
        ·
          by_cases h : R < 721
          · exact erdos1011PriceN41S10A5L7Range719 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range721 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_35

end ProofLab.Erdos1011N41
