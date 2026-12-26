import ProofLab.Erdos1011PriceS10A7L5EdgeRange1018
import ProofLab.Erdos1011PriceS10A7L5EdgeRange1019
import ProofLab.Erdos1011PriceS10A7L5EdgeRange1020
import ProofLab.Erdos1011PriceS10A7L5EdgeRange1021
import ProofLab.Erdos1011PriceS10A7L5EdgeRange1022
import ProofLab.Erdos1011PriceS10A7L5EdgeRange1023

theorem erdos1011PriceS10A7L5EdgeGroup0_78 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  by_cases h : R < 1019
  · exact erdos1011PriceS10A7L5EdgeRange1018 (by omega) hJ hsub
  ·
    by_cases h : R < 1020
    · exact erdos1011PriceS10A7L5EdgeRange1019 (by omega) hJ hsub
    ·
      by_cases h : R < 1021
      · exact erdos1011PriceS10A7L5EdgeRange1020 (by omega) hJ hsub
      ·
        by_cases h : R < 1022
        · exact erdos1011PriceS10A7L5EdgeRange1021 (by omega) hJ hsub
        ·
          by_cases h : R < 1023
          · exact erdos1011PriceS10A7L5EdgeRange1022 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A7L5EdgeRange1023 (by omega) hJ hsub

#print axioms erdos1011PriceS10A7L5EdgeGroup0_78
