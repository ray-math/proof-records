import ProofLab.Erdos1011PriceN41S10A5L9Group0_18
import ProofLab.Erdos1011PriceN41S10A5L9Group0_19
import ProofLab.Erdos1011PriceN41S10A5L9Group0_20
import ProofLab.Erdos1011PriceN41S10A5L9Group0_21
import ProofLab.Erdos1011PriceN41S10A5L9Group0_22
import ProofLab.Erdos1011PriceN41S10A5L9Group0_23

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group1_3 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 633) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 511
  · exact erdos1011PriceN41S10A5L9Group0_18 (by omega) hJ hsub
  ·
    by_cases h : R < 553
    · exact erdos1011PriceN41S10A5L9Group0_19 (by omega) hJ hsub
    ·
      by_cases h : R < 575
      · exact erdos1011PriceN41S10A5L9Group0_20 (by omega) hJ hsub
      ·
        by_cases h : R < 599
        · exact erdos1011PriceN41S10A5L9Group0_21 (by omega) hJ hsub
        ·
          by_cases h : R < 618
          · exact erdos1011PriceN41S10A5L9Group0_22 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Group0_23 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group1_3

end ProofLab.Erdos1011N41
