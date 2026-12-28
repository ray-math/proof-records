import ProofLab.Erdos1011PriceN41S10A5L9Range921
import ProofLab.Erdos1011PriceN41S10A5L9Range923
import ProofLab.Erdos1011PriceN41S10A5L9Range925
import ProofLab.Erdos1011PriceN41S10A5L9Range926
import ProofLab.Erdos1011PriceN41S10A5L9Range927
import ProofLab.Erdos1011PriceN41S10A5L9Range929

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_48 {R J : Nat}
    (hR : 921 ≤ R ∧ R < 932) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 923
  · exact erdos1011PriceN41S10A5L9Range921 (by omega) hJ hsub
  ·
    by_cases h : R < 925
    · exact erdos1011PriceN41S10A5L9Range923 (by omega) hJ hsub
    ·
      by_cases h : R < 926
      · exact erdos1011PriceN41S10A5L9Range925 (by omega) hJ hsub
      ·
        by_cases h : R < 927
        · exact erdos1011PriceN41S10A5L9Range926 (by omega) hJ hsub
        ·
          by_cases h : R < 929
          · exact erdos1011PriceN41S10A5L9Range927 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range929 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_48

end ProofLab.Erdos1011N41
