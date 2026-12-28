import ProofLab.Erdos1011PriceN41S10A5L9Range843
import ProofLab.Erdos1011PriceN41S10A5L9Range845
import ProofLab.Erdos1011PriceN41S10A5L9Range847
import ProofLab.Erdos1011PriceN41S10A5L9Range849
import ProofLab.Erdos1011PriceN41S10A5L9Range851
import ProofLab.Erdos1011PriceN41S10A5L9Range853

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_40 {R J : Nat}
    (hR : 843 ≤ R ∧ R < 854) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 845
  · exact erdos1011PriceN41S10A5L9Range843 (by omega) hJ hsub
  ·
    by_cases h : R < 847
    · exact erdos1011PriceN41S10A5L9Range845 (by omega) hJ hsub
    ·
      by_cases h : R < 849
      · exact erdos1011PriceN41S10A5L9Range847 (by omega) hJ hsub
      ·
        by_cases h : R < 851
        · exact erdos1011PriceN41S10A5L9Range849 (by omega) hJ hsub
        ·
          by_cases h : R < 853
          · exact erdos1011PriceN41S10A5L9Range851 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range853 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_40

end ProofLab.Erdos1011N41
