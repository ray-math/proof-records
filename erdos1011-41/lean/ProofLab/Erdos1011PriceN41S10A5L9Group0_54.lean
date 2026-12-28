import ProofLab.Erdos1011PriceN41S10A5L9Range974
import ProofLab.Erdos1011PriceN41S10A5L9Range975
import ProofLab.Erdos1011PriceN41S10A5L9Range976
import ProofLab.Erdos1011PriceN41S10A5L9Range978
import ProofLab.Erdos1011PriceN41S10A5L9Range979
import ProofLab.Erdos1011PriceN41S10A5L9Range980

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_54 {R J : Nat}
    (hR : 974 ≤ R ∧ R < 981) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 975
  · exact erdos1011PriceN41S10A5L9Range974 (by omega) hJ hsub
  ·
    by_cases h : R < 976
    · exact erdos1011PriceN41S10A5L9Range975 (by omega) hJ hsub
    ·
      by_cases h : R < 978
      · exact erdos1011PriceN41S10A5L9Range976 (by omega) hJ hsub
      ·
        by_cases h : R < 979
        · exact erdos1011PriceN41S10A5L9Range978 (by omega) hJ hsub
        ·
          by_cases h : R < 980
          · exact erdos1011PriceN41S10A5L9Range979 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range980 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_54

end ProofLab.Erdos1011N41
