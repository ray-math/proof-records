import ProofLab.Erdos1011U8L5Batch0
import ProofLab.Erdos1011U8L5Batch1
import ProofLab.Erdos1011U8L5Batch2
import ProofLab.Erdos1011U8L5Batch3


/- s=8, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU8L5 {r j : Nat} (hr : r < 256)
    (hj : j ∈ erdos1011UnivU8L5) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU8L5 ∨
    (r, j) ∈ erdos1011BadU8L5 ∨
      erdos1011Row erdos1011UnivU8L5 r j
        (erdos1011PricesU8L5 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU8L5 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 8 33 r := by
  have hcases : (0 ≤ r ∧ r < 0+119) ∨
      (119 ≤ r ∧ r < 119+72) ∨
      (191 ≤ r ∧ r < 191+44) ∨
      (235 ≤ r ∧ r < 235+21) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5_eq
      (fun i hi => erdos1011_univU8L5_lt hi)
      erdos1011_univU8L5_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5_eq
      (fun i hi => erdos1011_univU8L5_lt hi)
      erdos1011_univU8L5_complete_119 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5_eq
      (fun i hi => erdos1011_univU8L5_lt hi)
      erdos1011_univU8L5_complete_191 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5_eq
      (fun i hi => erdos1011_univU8L5_lt hi)
      erdos1011_univU8L5_complete_235 h (by omega) hj hjr

#print axioms erdos1011_completeU8L5
