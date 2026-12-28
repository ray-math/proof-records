import ProofLab.Erdos1011PriceN41S10A6L5StarRange506
import ProofLab.Erdos1011PriceN41S10A6L5StarRange507
import ProofLab.Erdos1011PriceN41S10A6L5StarRange508
import ProofLab.Erdos1011PriceN41S10A6L5StarRange509
import ProofLab.Erdos1011PriceN41S10A6L5StarRange510
import ProofLab.Erdos1011PriceN41S10A6L5StarRange511

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_28 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 512) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 507
  · exact erdos1011PriceN41S10A6L5StarRange506 (by omega) hJ hsub
  ·
    by_cases h : R < 508
    · exact erdos1011PriceN41S10A6L5StarRange507 (by omega) hJ hsub
    ·
      by_cases h : R < 509
      · exact erdos1011PriceN41S10A6L5StarRange508 (by omega) hJ hsub
      ·
        by_cases h : R < 510
        · exact erdos1011PriceN41S10A6L5StarRange509 (by omega) hJ hsub
        ·
          by_cases h : R < 511
          · exact erdos1011PriceN41S10A6L5StarRange510 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange511 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_28

end ProofLab.Erdos1011N41
