import ProofLab.Erdos1011U8L7Batch0
import ProofLab.Erdos1011U8L7Batch1
import ProofLab.Erdos1011U8L7Batch2
import ProofLab.Erdos1011U8L7Batch3

/- s=8, ℓ=7 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU8L7 {r j : Nat} (hr : r < 256)
    (hj : j ∈ erdos1011UnivU8L7) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU8L7 ∨
    (r, j) ∈ erdos1011BadU8L7 ∨
      erdos1011Row erdos1011UnivU8L7 r j
        (erdos1011PricesU8L7 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU8L7 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 8 30 r := by
  have hcases : (0 ≤ r ∧ r < 0+112) ∨
      (112 ≤ r ∧ r < 112+67) ∨
      (179 ≤ r ∧ r < 179+40) ∨
      (219 ≤ r ∧ r < 219+37) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L7_eq
      (fun i hi => erdos1011_univU8L7_lt hi)
      erdos1011_univU8L7_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L7_eq
      (fun i hi => erdos1011_univU8L7_lt hi)
      erdos1011_univU8L7_complete_112 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L7_eq
      (fun i hi => erdos1011_univU8L7_lt hi)
      erdos1011_univU8L7_complete_179 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L7_eq
      (fun i hi => erdos1011_univU8L7_lt hi)
      erdos1011_univU8L7_complete_219 h (by omega) hj hjr

#print axioms erdos1011_completeU8L7
