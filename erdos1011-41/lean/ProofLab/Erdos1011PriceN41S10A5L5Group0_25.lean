import ProofLab.Erdos1011PriceN41S10A5L5Range487
import ProofLab.Erdos1011PriceN41S10A5L5Range488
import ProofLab.Erdos1011PriceN41S10A5L5Range489
import ProofLab.Erdos1011PriceN41S10A5L5Range490
import ProofLab.Erdos1011PriceN41S10A5L5Range491
import ProofLab.Erdos1011PriceN41S10A5L5Range492

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A5L5Group0_25 {R J : Nat}
    (hR : 487 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A5L5Bad) := by
  by_cases h : R < 488
  · exact erdos1011PriceN41S10A5L5Range487 (by omega) hJ hsub
  ·
    by_cases h : R < 489
    · exact erdos1011PriceN41S10A5L5Range488 (by omega) hJ hsub
    ·
      by_cases h : R < 490
      · exact erdos1011PriceN41S10A5L5Range489 (by omega) hJ hsub
      ·
        by_cases h : R < 491
        · exact erdos1011PriceN41S10A5L5Range490 (by omega) hJ hsub
        ·
          by_cases h : R < 492
          · exact erdos1011PriceN41S10A5L5Range491 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A5L5Range492 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A5L5Group0_25

end ProofLab.Erdos1011N41
