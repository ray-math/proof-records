import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_60
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_61
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_62
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_63
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_64
import ProofLab.Erdos1011PriceN41S10A7L5EdgeGroup0_65

namespace ProofLab.Erdos1011N41

theorem erdos1011PriceN41S10A7L5EdgeGroup1_10 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 941) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41S10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceN41S10A7L5EdgeBad) := by
  by_cases h : R < 896
  · exact erdos1011PriceN41S10A7L5EdgeGroup0_60 (by omega) hJ hsub
  ·
    by_cases h : R < 910
    · exact erdos1011PriceN41S10A7L5EdgeGroup0_61 (by omega) hJ hsub
    ·
      by_cases h : R < 919
      · exact erdos1011PriceN41S10A7L5EdgeGroup0_62 (by omega) hJ hsub
      ·
        by_cases h : R < 926
        · exact erdos1011PriceN41S10A7L5EdgeGroup0_63 (by omega) hJ hsub
        ·
          by_cases h : R < 935
          · exact erdos1011PriceN41S10A7L5EdgeGroup0_64 (by omega) hJ hsub
          ·
            exact erdos1011PriceN41S10A7L5EdgeGroup0_65 (by omega) hJ hsub

#print axioms erdos1011PriceN41S10A7L5EdgeGroup1_10

end ProofLab.Erdos1011N41
