import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange959
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange960
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange963
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange965
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange966
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange967

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_62 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 968) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 960
  · exact erdos1011PriceN41S10A6L7EdgeRange959 (by omega) hJ hsub
  ·
    by_cases h : R < 963
    · exact erdos1011PriceN41S10A6L7EdgeRange960 (by omega) hJ hsub
    ·
      by_cases h : R < 965
      · exact erdos1011PriceN41S10A6L7EdgeRange963 (by omega) hJ hsub
      ·
        by_cases h : R < 966
        · exact erdos1011PriceN41S10A6L7EdgeRange965 (by omega) hJ hsub
        ·
          by_cases h : R < 967
          · exact erdos1011PriceN41S10A6L7EdgeRange966 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange967 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_62

end ProofLab.Erdos1011N41
