import ProofLab.Erdos1011PriceN41S10A5L5Group0_36
import ProofLab.Erdos1011PriceN41S10A5L5Group0_37
import ProofLab.Erdos1011PriceN41S10A5L5Group0_38
import ProofLab.Erdos1011PriceN41S10A5L5Group0_39
import ProofLab.Erdos1011PriceN41S10A5L5Group0_40
import ProofLab.Erdos1011PriceN41S10A5L5Group0_41

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group1_6 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 725) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 671
  · exact erdos1011PriceN41S10A5L5Group0_36 (by omega) hJ hsub
  ·
    by_cases h : R < 686
    · exact erdos1011PriceN41S10A5L5Group0_37 (by omega) hJ hsub
    ·
      by_cases h : R < 695
      · exact erdos1011PriceN41S10A5L5Group0_38 (by omega) hJ hsub
      ·
        by_cases h : R < 702
        · exact erdos1011PriceN41S10A5L5Group0_39 (by omega) hJ hsub
        ·
          by_cases h : R < 715
          · exact erdos1011PriceN41S10A5L5Group0_40 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Group0_41 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group1_6

end ProofLab.Erdos1011N41
