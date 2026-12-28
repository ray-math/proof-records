import ProofLab.Erdos1011PriceN41S10A5L9Range747
import ProofLab.Erdos1011PriceN41S10A5L9Range748
import ProofLab.Erdos1011PriceN41S10A5L9Range749
import ProofLab.Erdos1011PriceN41S10A5L9Range750
import ProofLab.Erdos1011PriceN41S10A5L9Range751
import ProofLab.Erdos1011PriceN41S10A5L9Range752

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_33 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 755) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 748
  · exact erdos1011PriceN41S10A5L9Range747 (by omega) hJ hsub
  ·
    by_cases h : R < 749
    · exact erdos1011PriceN41S10A5L9Range748 (by omega) hJ hsub
    ·
      by_cases h : R < 750
      · exact erdos1011PriceN41S10A5L9Range749 (by omega) hJ hsub
      ·
        by_cases h : R < 751
        · exact erdos1011PriceN41S10A5L9Range750 (by omega) hJ hsub
        ·
          by_cases h : R < 752
          · exact erdos1011PriceN41S10A5L9Range751 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range752 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_33

end ProofLab.Erdos1011N41
