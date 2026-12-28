import ProofLab.Erdos1011PriceN41S10A5L9Range115
import ProofLab.Erdos1011PriceN41S10A5L9Range120
import ProofLab.Erdos1011PriceN41S10A5L9Range125
import ProofLab.Erdos1011PriceN41S10A5L9Range129
import ProofLab.Erdos1011PriceN41S10A5L9Range142
import ProofLab.Erdos1011PriceN41S10A5L9Range150

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_2 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 156) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 120
  · exact erdos1011PriceN41S10A5L9Range115 (by omega) hJ hsub
  ·
    by_cases h : R < 125
    · exact erdos1011PriceN41S10A5L9Range120 (by omega) hJ hsub
    ·
      by_cases h : R < 129
      · exact erdos1011PriceN41S10A5L9Range125 (by omega) hJ hsub
      ·
        by_cases h : R < 142
        · exact erdos1011PriceN41S10A5L9Range129 (by omega) hJ hsub
        ·
          by_cases h : R < 150
          · exact erdos1011PriceN41S10A5L9Range142 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range150 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_2

end ProofLab.Erdos1011N41
