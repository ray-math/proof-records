import ProofLab.Erdos1011PriceN41S10A5L5Range846
import ProofLab.Erdos1011PriceN41S10A5L5Range847
import ProofLab.Erdos1011PriceN41S10A5L5Range849
import ProofLab.Erdos1011PriceN41S10A5L5Range851
import ProofLab.Erdos1011PriceN41S10A5L5Range853
import ProofLab.Erdos1011PriceN41S10A5L5Range854

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_54 {R J : Nat}
    (hR : 846 ≤ R ∧ R < 855) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 847
  · exact erdos1011PriceN41S10A5L5Range846 (by omega) hJ hsub
  ·
    by_cases h : R < 849
    · exact erdos1011PriceN41S10A5L5Range847 (by omega) hJ hsub
    ·
      by_cases h : R < 851
      · exact erdos1011PriceN41S10A5L5Range849 (by omega) hJ hsub
      ·
        by_cases h : R < 853
        · exact erdos1011PriceN41S10A5L5Range851 (by omega) hJ hsub
        ·
          by_cases h : R < 854
          · exact erdos1011PriceN41S10A5L5Range853 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range854 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_54

end ProofLab.Erdos1011N41
