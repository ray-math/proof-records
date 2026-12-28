import ProofLab.Erdos1011PriceN41S10A5L5Range715
import ProofLab.Erdos1011PriceN41S10A5L5Range717
import ProofLab.Erdos1011PriceN41S10A5L5Range718
import ProofLab.Erdos1011PriceN41S10A5L5Range719
import ProofLab.Erdos1011PriceN41S10A5L5Range721
import ProofLab.Erdos1011PriceN41S10A5L5Range723

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_41 {R J : Nat}
    (hR : 715 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 717
  · exact erdos1011PriceN41S10A5L5Range715 (by omega) hJ hsub
  ·
    by_cases h : R < 718
    · exact erdos1011PriceN41S10A5L5Range717 (by omega) hJ hsub
    ·
      by_cases h : R < 719
      · exact erdos1011PriceN41S10A5L5Range718 (by omega) hJ hsub
      ·
        by_cases h : R < 721
        · exact erdos1011PriceN41S10A5L5Range719 (by omega) hJ hsub
        ·
          by_cases h : R < 723
          · exact erdos1011PriceN41S10A5L5Range721 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range723 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_41

end ProofLab.Erdos1011N41
