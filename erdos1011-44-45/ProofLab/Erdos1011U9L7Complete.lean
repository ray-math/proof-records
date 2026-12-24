import ProofLab.Erdos1011U9L7Batch0
import ProofLab.Erdos1011U9L7Batch1
import ProofLab.Erdos1011U9L7Batch2
import ProofLab.Erdos1011U9L7Batch3

/- s=9, ℓ=7 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU9L7 {r j : Nat} (hr : r < 512)
    (hj : j ∈ erdos1011UnivU9L7) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU9L7 ∨
    (r, j) ∈ erdos1011BadU9L7 ∨
      erdos1011Row erdos1011UnivU9L7 r j
        (erdos1011PricesU9L7 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU9L7 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 9 43 r := by
  have hcases : (0 ≤ r ∧ r < 0+223) ∨
      (223 ≤ r ∧ r < 223+143) ∨
      (366 ≤ r ∧ r < 366+84) ∨
      (450 ≤ r ∧ r < 450+62) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L7_eq
      (fun i hi => erdos1011_univU9L7_lt hi)
      erdos1011_univU9L7_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L7_eq
      (fun i hi => erdos1011_univU9L7_lt hi)
      erdos1011_univU9L7_complete_223 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L7_eq
      (fun i hi => erdos1011_univU9L7_lt hi)
      erdos1011_univU9L7_complete_366 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L7_eq
      (fun i hi => erdos1011_univU9L7_lt hi)
      erdos1011_univU9L7_complete_450 h (by omega) hj hjr

#print axioms erdos1011_completeU9L7
