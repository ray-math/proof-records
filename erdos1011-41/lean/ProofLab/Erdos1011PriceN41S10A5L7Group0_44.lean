import ProofLab.Erdos1011PriceN41S10A5L7Range807
import ProofLab.Erdos1011PriceN41S10A5L7Range809
import ProofLab.Erdos1011PriceN41S10A5L7Range811
import ProofLab.Erdos1011PriceN41S10A5L7Range813
import ProofLab.Erdos1011PriceN41S10A5L7Range814
import ProofLab.Erdos1011PriceN41S10A5L7Range815

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L7Group0_44 {R J : Nat}
    (hR : 807 ≤ R ∧ R < 817) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L7Bad) := by
  by_cases h : R < 809
  · exact erdos1011PriceN41S10A5L7Range807 (by omega) hJ hsub
  ·
    by_cases h : R < 811
    · exact erdos1011PriceN41S10A5L7Range809 (by omega) hJ hsub
    ·
      by_cases h : R < 813
      · exact erdos1011PriceN41S10A5L7Range811 (by omega) hJ hsub
      ·
        by_cases h : R < 814
        · exact erdos1011PriceN41S10A5L7Range813 (by omega) hJ hsub
        ·
          by_cases h : R < 815
          · exact erdos1011PriceN41S10A5L7Range814 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L7Range815 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L7Group0_44

end ProofLab.Erdos1011N41
