import ProofLab.Erdos1011PriceN41S10A5L5Group0_72
import ProofLab.Erdos1011PriceN41S10A5L5Group0_73
import ProofLab.Erdos1011PriceN41S10A5L5Group0_74
import ProofLab.Erdos1011PriceN41S10A5L5Group0_75
import ProofLab.Erdos1011PriceN41S10A5L5Group0_76
import ProofLab.Erdos1011PriceN41S10A5L5Group0_77

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group1_12 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 988
  · exact erdos1011PriceN41S10A5L5Group0_72 (by omega) hJ hsub
  ·
    by_cases h : R < 994
    · exact erdos1011PriceN41S10A5L5Group0_73 (by omega) hJ hsub
    ·
      by_cases h : R < 1000
      · exact erdos1011PriceN41S10A5L5Group0_74 (by omega) hJ hsub
      ·
        by_cases h : R < 1006
        · exact erdos1011PriceN41S10A5L5Group0_75 (by omega) hJ hsub
        ·
          by_cases h : R < 1012
          · exact erdos1011PriceN41S10A5L5Group0_76 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Group0_77 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group1_12

end ProofLab.Erdos1011N41
