import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange445
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange446
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange447
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange448
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange453
import ProofLab.Erdos1011PriceN41S10A6L7EdgeRange456

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A6L7EdgeGroup0_17 {R J : Nat}
    (hR : 445 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A6L7EdgeBad) := by
  by_cases h : R < 446
  · exact erdos1011PriceN41S10A6L7EdgeRange445 (by omega) hJ hsub
  ·
    by_cases h : R < 447
    · exact erdos1011PriceN41S10A6L7EdgeRange446 (by omega) hJ hsub
    ·
      by_cases h : R < 448
      · exact erdos1011PriceN41S10A6L7EdgeRange447 (by omega) hJ hsub
      ·
        by_cases h : R < 453
        · exact erdos1011PriceN41S10A6L7EdgeRange448 (by omega) hJ hsub
        ·
          by_cases h : R < 456
          · exact erdos1011PriceN41S10A6L7EdgeRange453 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A6L7EdgeRange456 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A6L7EdgeGroup0_17

end ProofLab.Erdos1011N41
