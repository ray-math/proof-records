import ProofLab.Erdos1011PriceN41S10A5L7Range959
import ProofLab.Erdos1011PriceN41S10A5L7Range960
import ProofLab.Erdos1011PriceN41S10A5L7Range963
import ProofLab.Erdos1011PriceN41S10A5L7Range965
import ProofLab.Erdos1011PriceN41S10A5L7Range966
import ProofLab.Erdos1011PriceN41S10A5L7Range967

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_62 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 968) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 960
  · exact erdos1011PriceN41S10A5L7Range959 (by omega) hJ hsub
  ·
    by_cases h : R < 963
    · exact erdos1011PriceN41S10A5L7Range960 (by omega) hJ hsub
    ·
      by_cases h : R < 965
      · exact erdos1011PriceN41S10A5L7Range963 (by omega) hJ hsub
      ·
        by_cases h : R < 966
        · exact erdos1011PriceN41S10A5L7Range965 (by omega) hJ hsub
        ·
          by_cases h : R < 967
          · exact erdos1011PriceN41S10A5L7Range966 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range967 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_62

end ProofLab.Erdos1011N41
