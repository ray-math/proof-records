import ProofLab.Erdos1011PriceN41S10A5L9Range906
import ProofLab.Erdos1011PriceN41S10A5L9Range909
import ProofLab.Erdos1011PriceN41S10A5L9Range911
import ProofLab.Erdos1011PriceN41S10A5L9Range914
import ProofLab.Erdos1011PriceN41S10A5L9Range917
import ProofLab.Erdos1011PriceN41S10A5L9Range919

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_47 {R J : Nat}
    (hR : 906 ≤ R ∧ R < 921) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 909
  · exact erdos1011PriceN41S10A5L9Range906 (by omega) hJ hsub
  ·
    by_cases h : R < 911
    · exact erdos1011PriceN41S10A5L9Range909 (by omega) hJ hsub
    ·
      by_cases h : R < 914
      · exact erdos1011PriceN41S10A5L9Range911 (by omega) hJ hsub
      ·
        by_cases h : R < 917
        · exact erdos1011PriceN41S10A5L9Range914 (by omega) hJ hsub
        ·
          by_cases h : R < 919
          · exact erdos1011PriceN41S10A5L9Range917 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range919 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_47

end ProofLab.Erdos1011N41
