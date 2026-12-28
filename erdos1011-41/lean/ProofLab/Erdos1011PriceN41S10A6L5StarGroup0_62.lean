import ProofLab.Erdos1011PriceN41S10A6L5StarRange910
import ProofLab.Erdos1011PriceN41S10A6L5StarRange911
import ProofLab.Erdos1011PriceN41S10A6L5StarRange913
import ProofLab.Erdos1011PriceN41S10A6L5StarRange915
import ProofLab.Erdos1011PriceN41S10A6L5StarRange917
import ProofLab.Erdos1011PriceN41S10A6L5StarRange918

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_62 {R J : Nat}
    (hR : 910 ≤ R ∧ R < 919) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 911
  · exact erdos1011PriceN41S10A6L5StarRange910 (by omega) hJ hsub
  ·
    by_cases h : R < 913
    · exact erdos1011PriceN41S10A6L5StarRange911 (by omega) hJ hsub
    ·
      by_cases h : R < 915
      · exact erdos1011PriceN41S10A6L5StarRange913 (by omega) hJ hsub
      ·
        by_cases h : R < 917
        · exact erdos1011PriceN41S10A6L5StarRange915 (by omega) hJ hsub
        ·
          by_cases h : R < 918
          · exact erdos1011PriceN41S10A6L5StarRange917 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange918 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_62

end ProofLab.Erdos1011N41
