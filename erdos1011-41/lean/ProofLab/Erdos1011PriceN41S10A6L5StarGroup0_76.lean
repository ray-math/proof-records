import ProofLab.Erdos1011PriceN41S10A6L5StarRange1006
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1007
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1008
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1009
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1010
import ProofLab.Erdos1011PriceN41S10A6L5StarRange1011

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_76 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 1007
  · exact erdos1011PriceN41S10A6L5StarRange1006 (by omega) hJ hsub
  ·
    by_cases h : R < 1008
    · exact erdos1011PriceN41S10A6L5StarRange1007 (by omega) hJ hsub
    ·
      by_cases h : R < 1009
      · exact erdos1011PriceN41S10A6L5StarRange1008 (by omega) hJ hsub
      ·
        by_cases h : R < 1010
        · exact erdos1011PriceN41S10A6L5StarRange1009 (by omega) hJ hsub
        ·
          by_cases h : R < 1011
          · exact erdos1011PriceN41S10A6L5StarRange1010 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange1011 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_76

end ProofLab.Erdos1011N41
