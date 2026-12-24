import ProofLab.Erdos1011U10L7Batch0
import ProofLab.Erdos1011U10L7Batch1
import ProofLab.Erdos1011U10L7Batch2
import ProofLab.Erdos1011U10L7Batch3
import ProofLab.Erdos1011U10L7Batch4
import ProofLab.Erdos1011U10L7Batch5

/- s=10, ℓ=7 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L7 {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L7) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L7 ∨
    (r, j) ∈ erdos1011BadU10L7 ∨
      erdos1011Row erdos1011UnivU10L7 r j
        (erdos1011PricesU10L7 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L7 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 59 r := by
  have hcases : (0 ≤ r ∧ r < 0+364) ∨
      (364 ≤ r ∧ r < 364+145) ∨
      (509 ≤ r ∧ r < 509+214) ∨
      (723 ≤ r ∧ r < 723+135) ∨
      (858 ≤ r ∧ r < 858+94) ∨
      (952 ≤ r ∧ r < 952+72) := by omega
  rcases hcases with h | h | h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7_eq
      (fun i hi => erdos1011_univU10L7_lt hi)
      erdos1011_univU10L7_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7_eq
      (fun i hi => erdos1011_univU10L7_lt hi)
      erdos1011_univU10L7_complete_364 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7_eq
      (fun i hi => erdos1011_univU10L7_lt hi)
      erdos1011_univU10L7_complete_509 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7_eq
      (fun i hi => erdos1011_univU10L7_lt hi)
      erdos1011_univU10L7_complete_723 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7_eq
      (fun i hi => erdos1011_univU10L7_lt hi)
      erdos1011_univU10L7_complete_858 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7_eq
      (fun i hi => erdos1011_univU10L7_lt hi)
      erdos1011_univU10L7_complete_952 h (by omega) hj hjr

#print axioms erdos1011_completeU10L7
