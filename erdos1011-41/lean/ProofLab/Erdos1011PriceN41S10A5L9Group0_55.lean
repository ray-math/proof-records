import ProofLab.Erdos1011PriceN41S10A5L9Range981
import ProofLab.Erdos1011PriceN41S10A5L9Range982
import ProofLab.Erdos1011PriceN41S10A5L9Range983
import ProofLab.Erdos1011PriceN41S10A5L9Range984
import ProofLab.Erdos1011PriceN41S10A5L9Range986
import ProofLab.Erdos1011PriceN41S10A5L9Range987

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_55 {R J : Nat}
    (hR : 981 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 982
  · exact erdos1011PriceN41S10A5L9Range981 (by omega) hJ hsub
  ·
    by_cases h : R < 983
    · exact erdos1011PriceN41S10A5L9Range982 (by omega) hJ hsub
    ·
      by_cases h : R < 984
      · exact erdos1011PriceN41S10A5L9Range983 (by omega) hJ hsub
      ·
        by_cases h : R < 986
        · exact erdos1011PriceN41S10A5L9Range984 (by omega) hJ hsub
        ·
          by_cases h : R < 987
          · exact erdos1011PriceN41S10A5L9Range986 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range987 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_55

end ProofLab.Erdos1011N41
