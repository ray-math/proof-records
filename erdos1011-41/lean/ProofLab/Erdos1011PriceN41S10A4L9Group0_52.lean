import ProofLab.Erdos1011PriceN41S10A4L9Range957
import ProofLab.Erdos1011PriceN41S10A4L9Range958
import ProofLab.Erdos1011PriceN41S10A4L9Range959
import ProofLab.Erdos1011PriceN41S10A4L9Range960
import ProofLab.Erdos1011PriceN41S10A4L9Range964
import ProofLab.Erdos1011PriceN41S10A4L9Range967

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_52 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 969) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 958
  · exact erdos1011PriceN41S10A4L9Range957 (by omega) hJ hsub
  ·
    by_cases h : R < 959
    · exact erdos1011PriceN41S10A4L9Range958 (by omega) hJ hsub
    ·
      by_cases h : R < 960
      · exact erdos1011PriceN41S10A4L9Range959 (by omega) hJ hsub
      ·
        by_cases h : R < 964
        · exact erdos1011PriceN41S10A4L9Range960 (by omega) hJ hsub
        ·
          by_cases h : R < 967
          · exact erdos1011PriceN41S10A4L9Range964 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range967 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_52

end ProofLab.Erdos1011N41
