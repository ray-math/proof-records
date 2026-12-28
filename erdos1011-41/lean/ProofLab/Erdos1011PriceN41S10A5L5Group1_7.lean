import ProofLab.Erdos1011PriceN41S10A5L5Group0_42
import ProofLab.Erdos1011PriceN41S10A5L5Group0_43
import ProofLab.Erdos1011PriceN41S10A5L5Group0_44
import ProofLab.Erdos1011PriceN41S10A5L5Group0_45
import ProofLab.Erdos1011PriceN41S10A5L5Group0_46
import ProofLab.Erdos1011PriceN41S10A5L5Group0_47

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group1_7 {R J : Nat}
    (hR : 725 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 732
  · exact erdos1011PriceN41S10A5L5Group0_42 (by omega) hJ hsub
  ·
    by_cases h : R < 741
    · exact erdos1011PriceN41S10A5L5Group0_43 (by omega) hJ hsub
    ·
      by_cases h : R < 747
      · exact erdos1011PriceN41S10A5L5Group0_44 (by omega) hJ hsub
      ·
        by_cases h : R < 754
        · exact erdos1011PriceN41S10A5L5Group0_45 (by omega) hJ hsub
        ·
          by_cases h : R < 760
          · exact erdos1011PriceN41S10A5L5Group0_46 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Group0_47 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group1_7

end ProofLab.Erdos1011N41
