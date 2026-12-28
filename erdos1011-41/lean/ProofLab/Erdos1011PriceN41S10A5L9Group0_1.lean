import ProofLab.Erdos1011PriceN41S10A5L9Range74
import ProofLab.Erdos1011PriceN41S10A5L9Range83
import ProofLab.Erdos1011PriceN41S10A5L9Range90
import ProofLab.Erdos1011PriceN41S10A5L9Range95
import ProofLab.Erdos1011PriceN41S10A5L9Range103
import ProofLab.Erdos1011PriceN41S10A5L9Range109

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_1 {R J : Nat}
    (hR : 74 ≤ R ∧ R < 115) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 83
  · exact erdos1011PriceN41S10A5L9Range74 (by omega) hJ hsub
  ·
    by_cases h : R < 90
    · exact erdos1011PriceN41S10A5L9Range83 (by omega) hJ hsub
    ·
      by_cases h : R < 95
      · exact erdos1011PriceN41S10A5L9Range90 (by omega) hJ hsub
      ·
        by_cases h : R < 103
        · exact erdos1011PriceN41S10A5L9Range95 (by omega) hJ hsub
        ·
          by_cases h : R < 109
          · exact erdos1011PriceN41S10A5L9Range103 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range109 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_1

end ProofLab.Erdos1011N41
