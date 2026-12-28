import ProofLab.Erdos1011PriceN41S10A6L5StarRange702
import ProofLab.Erdos1011PriceN41S10A6L5StarRange703
import ProofLab.Erdos1011PriceN41S10A6L5StarRange704
import ProofLab.Erdos1011PriceN41S10A6L5StarRange709
import ProofLab.Erdos1011PriceN41S10A6L5StarRange711
import ProofLab.Erdos1011PriceN41S10A6L5StarRange713

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_40 {R J : Nat}
    (hR : 702 ≤ R ∧ R < 715) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 703
  · exact erdos1011PriceN41S10A6L5StarRange702 (by omega) hJ hsub
  ·
    by_cases h : R < 704
    · exact erdos1011PriceN41S10A6L5StarRange703 (by omega) hJ hsub
    ·
      by_cases h : R < 709
      · exact erdos1011PriceN41S10A6L5StarRange704 (by omega) hJ hsub
      ·
        by_cases h : R < 711
        · exact erdos1011PriceN41S10A6L5StarRange709 (by omega) hJ hsub
        ·
          by_cases h : R < 713
          · exact erdos1011PriceN41S10A6L5StarRange711 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange713 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_40

end ProofLab.Erdos1011N41
