import ProofLab.Erdos1011PriceN41S10A5L9Range885
import ProofLab.Erdos1011PriceN41S10A5L9Range886
import ProofLab.Erdos1011PriceN41S10A5L9Range887
import ProofLab.Erdos1011PriceN41S10A5L9Range888
import ProofLab.Erdos1011PriceN41S10A5L9Range890
import ProofLab.Erdos1011PriceN41S10A5L9Range891

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_45 {R J : Nat}
    (hR : 885 ≤ R ∧ R < 892) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 886
  · exact erdos1011PriceN41S10A5L9Range885 (by omega) hJ hsub
  ·
    by_cases h : R < 887
    · exact erdos1011PriceN41S10A5L9Range886 (by omega) hJ hsub
    ·
      by_cases h : R < 888
      · exact erdos1011PriceN41S10A5L9Range887 (by omega) hJ hsub
      ·
        by_cases h : R < 890
        · exact erdos1011PriceN41S10A5L9Range888 (by omega) hJ hsub
        ·
          by_cases h : R < 891
          · exact erdos1011PriceN41S10A5L9Range890 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range891 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_45

end ProofLab.Erdos1011N41
