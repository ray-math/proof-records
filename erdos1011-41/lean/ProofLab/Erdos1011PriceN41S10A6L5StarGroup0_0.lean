import ProofLab.Erdos1011PriceN41S10A6L5StarRange0
import ProofLab.Erdos1011PriceN41S10A6L5StarRange16
import ProofLab.Erdos1011PriceN41S10A6L5StarRange32
import ProofLab.Erdos1011PriceN41S10A6L5StarRange46
import ProofLab.Erdos1011PriceN41S10A6L5StarRange55
import ProofLab.Erdos1011PriceN41S10A6L5StarRange62

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 73) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 16
  · exact erdos1011PriceN41S10A6L5StarRange0 (by omega) hJ hsub
  ·
    by_cases h : R < 32
    · exact erdos1011PriceN41S10A6L5StarRange16 (by omega) hJ hsub
    ·
      by_cases h : R < 46
      · exact erdos1011PriceN41S10A6L5StarRange32 (by omega) hJ hsub
      ·
        by_cases h : R < 55
        · exact erdos1011PriceN41S10A6L5StarRange46 (by omega) hJ hsub
        ·
          by_cases h : R < 62
          · exact erdos1011PriceN41S10A6L5StarRange55 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange62 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_0

end ProofLab.Erdos1011N41
