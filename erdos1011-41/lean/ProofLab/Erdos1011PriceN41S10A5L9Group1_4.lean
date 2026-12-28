import ProofLab.Erdos1011PriceN41S10A5L9Group0_24
import ProofLab.Erdos1011PriceN41S10A5L9Group0_25
import ProofLab.Erdos1011PriceN41S10A5L9Group0_26
import ProofLab.Erdos1011PriceN41S10A5L9Group0_27
import ProofLab.Erdos1011PriceN41S10A5L9Group0_28
import ProofLab.Erdos1011PriceN41S10A5L9Group0_29

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group1_4 {R J : Nat}
    (hR : 633 ≤ R ∧ R < 717) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 649
  · exact erdos1011PriceN41S10A5L9Group0_24 (by omega) hJ hsub
  ·
    by_cases h : R < 669
    · exact erdos1011PriceN41S10A5L9Group0_25 (by omega) hJ hsub
    ·
      by_cases h : R < 683
      · exact erdos1011PriceN41S10A5L9Group0_26 (by omega) hJ hsub
      ·
        by_cases h : R < 693
        · exact erdos1011PriceN41S10A5L9Group0_27 (by omega) hJ hsub
        ·
          by_cases h : R < 701
          · exact erdos1011PriceN41S10A5L9Group0_28 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Group0_29 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group1_4

end ProofLab.Erdos1011N41
