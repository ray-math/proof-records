import ProofLab.Erdos1011PriceN41S10A6L5StarRange884
import ProofLab.Erdos1011PriceN41S10A6L5StarRange885
import ProofLab.Erdos1011PriceN41S10A6L5StarRange886
import ProofLab.Erdos1011PriceN41S10A6L5StarRange887
import ProofLab.Erdos1011PriceN41S10A6L5StarRange888
import ProofLab.Erdos1011PriceN41S10A6L5StarRange889

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_59 {R J : Nat}
    (hR : 884 ≤ R ∧ R < 890) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 885
  · exact erdos1011PriceN41S10A6L5StarRange884 (by omega) hJ hsub
  ·
    by_cases h : R < 886
    · exact erdos1011PriceN41S10A6L5StarRange885 (by omega) hJ hsub
    ·
      by_cases h : R < 887
      · exact erdos1011PriceN41S10A6L5StarRange886 (by omega) hJ hsub
      ·
        by_cases h : R < 888
        · exact erdos1011PriceN41S10A6L5StarRange887 (by omega) hJ hsub
        ·
          by_cases h : R < 889
          · exact erdos1011PriceN41S10A6L5StarRange888 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange889 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_59

end ProofLab.Erdos1011N41
