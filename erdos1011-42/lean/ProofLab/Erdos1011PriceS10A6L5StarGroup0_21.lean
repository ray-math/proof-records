import ProofLab.Erdos1011PriceS10A6L5StarRange448
import ProofLab.Erdos1011PriceS10A6L5StarRange453
import ProofLab.Erdos1011PriceS10A6L5StarRange455
import ProofLab.Erdos1011PriceS10A6L5StarRange457
import ProofLab.Erdos1011PriceS10A6L5StarRange459
import ProofLab.Erdos1011PriceS10A6L5StarRange461

theorem erdos1011PriceS10A6L5StarGroup0_21 {R J : Nat}
    (hR : 448 ≤ R ∧ R < 462) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  by_cases h : R < 453
  · exact erdos1011PriceS10A6L5StarRange448 (by omega) hJ hsub
  ·
    by_cases h : R < 455
    · exact erdos1011PriceS10A6L5StarRange453 (by omega) hJ hsub
    ·
      by_cases h : R < 457
      · exact erdos1011PriceS10A6L5StarRange455 (by omega) hJ hsub
      ·
        by_cases h : R < 459
        · exact erdos1011PriceS10A6L5StarRange457 (by omega) hJ hsub
        ·
          by_cases h : R < 461
          · exact erdos1011PriceS10A6L5StarRange459 (by omega) hJ hsub
          ·
            exact erdos1011PriceS10A6L5StarRange461 (by omega) hJ hsub

#print axioms erdos1011PriceS10A6L5StarGroup0_21
