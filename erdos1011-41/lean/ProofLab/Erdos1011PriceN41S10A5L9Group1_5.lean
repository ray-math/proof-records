import ProofLab.Erdos1011PriceN41S10A5L9Group0_30
import ProofLab.Erdos1011PriceN41S10A5L9Group0_31
import ProofLab.Erdos1011PriceN41S10A5L9Group0_32
import ProofLab.Erdos1011PriceN41S10A5L9Group0_33
import ProofLab.Erdos1011PriceN41S10A5L9Group0_34
import ProofLab.Erdos1011PriceN41S10A5L9Group0_35

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group1_5 {R J : Nat}
    (hR : 717 ≤ R ∧ R < 777) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 727
  · exact erdos1011PriceN41S10A5L9Group0_30 (by omega) hJ hsub
  ·
    by_cases h : R < 735
    · exact erdos1011PriceN41S10A5L9Group0_31 (by omega) hJ hsub
    ·
      by_cases h : R < 747
      · exact erdos1011PriceN41S10A5L9Group0_32 (by omega) hJ hsub
      ·
        by_cases h : R < 755
        · exact erdos1011PriceN41S10A5L9Group0_33 (by omega) hJ hsub
        ·
          by_cases h : R < 763
          · exact erdos1011PriceN41S10A5L9Group0_34 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Group0_35 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group1_5

end ProofLab.Erdos1011N41
