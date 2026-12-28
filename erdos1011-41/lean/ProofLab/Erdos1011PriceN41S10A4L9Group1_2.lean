import ProofLab.Erdos1011PriceN41S10A4L9Group0_12
import ProofLab.Erdos1011PriceN41S10A4L9Group0_13
import ProofLab.Erdos1011PriceN41S10A4L9Group0_14
import ProofLab.Erdos1011PriceN41S10A4L9Group0_15
import ProofLab.Erdos1011PriceN41S10A4L9Group0_16
import ProofLab.Erdos1011PriceN41S10A4L9Group0_17

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group1_2 {R J : Nat}
    (hR : 389 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 418
  · exact erdos1011PriceN41S10A4L9Group0_12 (by omega) hJ hsub
  ·
    by_cases h : R < 439
    · exact erdos1011PriceN41S10A4L9Group0_13 (by omega) hJ hsub
    ·
      by_cases h : R < 457
      · exact erdos1011PriceN41S10A4L9Group0_14 (by omega) hJ hsub
      ·
        by_cases h : R < 476
        · exact erdos1011PriceN41S10A4L9Group0_15 (by omega) hJ hsub
        ·
          by_cases h : R < 491
          · exact erdos1011PriceN41S10A4L9Group0_16 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Group0_17 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group1_2

end ProofLab.Erdos1011N41
