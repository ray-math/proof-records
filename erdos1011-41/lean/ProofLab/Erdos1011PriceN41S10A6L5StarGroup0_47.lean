import ProofLab.Erdos1011PriceN41S10A6L5StarRange760
import ProofLab.Erdos1011PriceN41S10A6L5StarRange761
import ProofLab.Erdos1011PriceN41S10A6L5StarRange762
import ProofLab.Erdos1011PriceN41S10A6L5StarRange763
import ProofLab.Erdos1011PriceN41S10A6L5StarRange764
import ProofLab.Erdos1011PriceN41S10A6L5StarRange765

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_47 {R J : Nat}
    (hR : 760 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 761
  · exact erdos1011PriceN41S10A6L5StarRange760 (by omega) hJ hsub
  ·
    by_cases h : R < 762
    · exact erdos1011PriceN41S10A6L5StarRange761 (by omega) hJ hsub
    ·
      by_cases h : R < 763
      · exact erdos1011PriceN41S10A6L5StarRange762 (by omega) hJ hsub
      ·
        by_cases h : R < 764
        · exact erdos1011PriceN41S10A6L5StarRange763 (by omega) hJ hsub
        ·
          by_cases h : R < 765
          · exact erdos1011PriceN41S10A6L5StarRange764 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange765 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_47

end ProofLab.Erdos1011N41
