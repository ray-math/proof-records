import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_60
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_61
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_62
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_63
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_64
import ProofLab.Erdos1011PriceN41S10A6L7EdgeGroup0_65

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup1_10 {R J : Nat}
    (hR : 947 ≤ R ∧ R < 988) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 953
  · exact erdos1011PriceN41S10A6L7EdgeGroup0_60 (by omega) hJ hsub
  ·
    by_cases h : R < 959
    · exact erdos1011PriceN41S10A6L7EdgeGroup0_61 (by omega) hJ hsub
    ·
      by_cases h : R < 968
      · exact erdos1011PriceN41S10A6L7EdgeGroup0_62 (by omega) hJ hsub
      ·
        by_cases h : R < 975
        · exact erdos1011PriceN41S10A6L7EdgeGroup0_63 (by omega) hJ hsub
        ·
          by_cases h : R < 982
          · exact erdos1011PriceN41S10A6L7EdgeGroup0_64 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeGroup0_65 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup1_10

end ProofLab.Erdos1011N41
