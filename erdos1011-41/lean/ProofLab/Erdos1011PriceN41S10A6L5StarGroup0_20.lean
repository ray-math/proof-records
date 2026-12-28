import ProofLab.Erdos1011PriceN41S10A6L5StarRange442
import ProofLab.Erdos1011PriceN41S10A6L5StarRange443
import ProofLab.Erdos1011PriceN41S10A6L5StarRange444
import ProofLab.Erdos1011PriceN41S10A6L5StarRange445
import ProofLab.Erdos1011PriceN41S10A6L5StarRange446
import ProofLab.Erdos1011PriceN41S10A6L5StarRange447

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L5StarGroup0_20 {R J : Nat}
    (hR : 442 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L5StarBad) := by
  by_cases h : R < 443
  · exact erdos1011PriceN41S10A6L5StarRange442 (by omega) hJ hsub
  ·
    by_cases h : R < 444
    · exact erdos1011PriceN41S10A6L5StarRange443 (by omega) hJ hsub
    ·
      by_cases h : R < 445
      · exact erdos1011PriceN41S10A6L5StarRange444 (by omega) hJ hsub
      ·
        by_cases h : R < 446
        · exact erdos1011PriceN41S10A6L5StarRange445 (by omega) hJ hsub
        ·
          by_cases h : R < 447
          · exact erdos1011PriceN41S10A6L5StarRange446 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L5StarRange447 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L5StarGroup0_20

end ProofLab.Erdos1011N41
