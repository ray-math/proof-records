import ProofLab.Erdos1011PriceN41S10A4L9Range323
import ProofLab.Erdos1011PriceN41S10A4L9Range330
import ProofLab.Erdos1011PriceN41S10A4L9Range334
import ProofLab.Erdos1011PriceN41S10A4L9Range339
import ProofLab.Erdos1011PriceN41S10A4L9Range343
import ProofLab.Erdos1011PriceN41S10A4L9Range346

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_9 {R J : Nat}
    (hR : 323 ≤ R ∧ R < 349) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 330
  · exact erdos1011PriceN41S10A4L9Range323 (by omega) hJ hsub
  ·
    by_cases h : R < 334
    · exact erdos1011PriceN41S10A4L9Range330 (by omega) hJ hsub
    ·
      by_cases h : R < 339
      · exact erdos1011PriceN41S10A4L9Range334 (by omega) hJ hsub
      ·
        by_cases h : R < 343
        · exact erdos1011PriceN41S10A4L9Range339 (by omega) hJ hsub
        ·
          by_cases h : R < 346
          · exact erdos1011PriceN41S10A4L9Range343 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range346 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_9

end ProofLab.Erdos1011N41
