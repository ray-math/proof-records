import ProofLab.Erdos1011PriceN41S10A4L5Range333
import ProofLab.Erdos1011PriceN41S10A4L5Range337
import ProofLab.Erdos1011PriceN41S10A4L5Range341
import ProofLab.Erdos1011PriceN41S10A4L5Range344
import ProofLab.Erdos1011PriceN41S10A4L5Range347
import ProofLab.Erdos1011PriceN41S10A4L5Range349

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L5Group0_12 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L5Bad) := by
  by_cases h : R < 337
  · exact erdos1011PriceN41S10A4L5Range333 (by omega) hJ hsub
  ·
    by_cases h : R < 341
    · exact erdos1011PriceN41S10A4L5Range337 (by omega) hJ hsub
    ·
      by_cases h : R < 344
      · exact erdos1011PriceN41S10A4L5Range341 (by omega) hJ hsub
      ·
        by_cases h : R < 347
        · exact erdos1011PriceN41S10A4L5Range344 (by omega) hJ hsub
        ·
          by_cases h : R < 349
          · exact erdos1011PriceN41S10A4L5Range347 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L5Range349 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L5Group0_12

end ProofLab.Erdos1011N41
