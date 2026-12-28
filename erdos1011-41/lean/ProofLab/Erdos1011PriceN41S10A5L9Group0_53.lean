import ProofLab.Erdos1011PriceN41S10A5L9Range960
import ProofLab.Erdos1011PriceN41S10A5L9Range964
import ProofLab.Erdos1011PriceN41S10A5L9Range967
import ProofLab.Erdos1011PriceN41S10A5L9Range969
import ProofLab.Erdos1011PriceN41S10A5L9Range971
import ProofLab.Erdos1011PriceN41S10A5L9Range973

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L9Group0_53 {R J : Nat}
    (hR : 960 ≤ R ∧ R < 974) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L9Bad) := by
  by_cases h : R < 964
  · exact erdos1011PriceN41S10A5L9Range960 (by omega) hJ hsub
  ·
    by_cases h : R < 967
    · exact erdos1011PriceN41S10A5L9Range964 (by omega) hJ hsub
    ·
      by_cases h : R < 969
      · exact erdos1011PriceN41S10A5L9Range967 (by omega) hJ hsub
      ·
        by_cases h : R < 971
        · exact erdos1011PriceN41S10A5L9Range969 (by omega) hJ hsub
        ·
          by_cases h : R < 973
          · exact erdos1011PriceN41S10A5L9Range971 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L9Range973 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L9Group0_53

end ProofLab.Erdos1011N41
