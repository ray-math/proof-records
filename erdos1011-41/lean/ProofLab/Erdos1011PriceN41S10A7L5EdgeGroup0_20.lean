import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange442
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange443
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange444
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange445
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange446
import ProofLab.Erdos1011PriceN41S10A7L5EdgeRange447

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup0_20 {R J : Nat}
    (hR : 442 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 443
  · exact erdos1011PriceN41S10A7L5EdgeRange442 (by omega) hJ hsub
  ·
    by_cases h : R < 444
    · exact erdos1011PriceN41S10A7L5EdgeRange443 (by omega) hJ hsub
    ·
      by_cases h : R < 445
      · exact erdos1011PriceN41S10A7L5EdgeRange444 (by omega) hJ hsub
      ·
        by_cases h : R < 446
        · exact erdos1011PriceN41S10A7L5EdgeRange445 (by omega) hJ hsub
        ·
          by_cases h : R < 447
          · exact erdos1011PriceN41S10A7L5EdgeRange446 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeRange447 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup0_20

end ProofLab.Erdos1011N41
