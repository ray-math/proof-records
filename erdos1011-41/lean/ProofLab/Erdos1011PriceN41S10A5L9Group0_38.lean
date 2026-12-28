import ProofLab.Erdos1011PriceN41S10A5L9Range815
import ProofLab.Erdos1011PriceN41S10A5L9Range818
import ProofLab.Erdos1011PriceN41S10A5L9Range821
import ProofLab.Erdos1011PriceN41S10A5L9Range823
import ProofLab.Erdos1011PriceN41S10A5L9Range825
import ProofLab.Erdos1011PriceN41S10A5L9Range827

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_38 {R J : Nat}
    (hR : 815 ≤ R ∧ R < 829) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 818
  · exact erdos1011PriceN41S10A5L9Range815 (by omega) hJ hsub
  ·
    by_cases h : R < 821
    · exact erdos1011PriceN41S10A5L9Range818 (by omega) hJ hsub
    ·
      by_cases h : R < 823
      · exact erdos1011PriceN41S10A5L9Range821 (by omega) hJ hsub
      ·
        by_cases h : R < 825
        · exact erdos1011PriceN41S10A5L9Range823 (by omega) hJ hsub
        ·
          by_cases h : R < 827
          · exact erdos1011PriceN41S10A5L9Range825 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range827 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_38

end ProofLab.Erdos1011N41
