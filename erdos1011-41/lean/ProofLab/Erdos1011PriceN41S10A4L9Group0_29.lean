import ProofLab.Erdos1011PriceN41S10A4L9Range702
import ProofLab.Erdos1011PriceN41S10A4L9Range703
import ProofLab.Erdos1011PriceN41S10A4L9Range704
import ProofLab.Erdos1011PriceN41S10A4L9Range710
import ProofLab.Erdos1011PriceN41S10A4L9Range714
import ProofLab.Erdos1011PriceN41S10A4L9Range717

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A4L9Group0_29 {R J : Nat}
    (hR : 702 ≤ R ∧ R < 719) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceN41S10A4L9Bad) := by
  by_cases h : R < 703
  · exact erdos1011PriceN41S10A4L9Range702 (by omega) hJ hsub
  ·
    by_cases h : R < 704
    · exact erdos1011PriceN41S10A4L9Range703 (by omega) hJ hsub
    ·
      by_cases h : R < 710
      · exact erdos1011PriceN41S10A4L9Range704 (by omega) hJ hsub
      ·
        by_cases h : R < 714
        · exact erdos1011PriceN41S10A4L9Range710 (by omega) hJ hsub
        ·
          by_cases h : R < 717
          · exact erdos1011PriceN41S10A4L9Range714 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A4L9Range717 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A4L9Group0_29

end ProofLab.Erdos1011N41
