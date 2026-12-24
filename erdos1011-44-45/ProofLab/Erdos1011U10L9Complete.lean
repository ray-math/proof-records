import ProofLab.Erdos1011U10L9Batch0
import ProofLab.Erdos1011U10L9Batch1
import ProofLab.Erdos1011U10L9Batch2
import ProofLab.Erdos1011U10L9Batch3
import ProofLab.Erdos1011U10L9Batch4

/- s=10, ℓ=9 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L9 {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L9) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L9 ∨
    (r, j) ∈ erdos1011BadU10L9 ∨
      erdos1011Row erdos1011UnivU10L9 r j
        (erdos1011PricesU10L9 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L9 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 55 r := by
  have hcases : (0 ≤ r ∧ r < 0+343) ∨
      (343 ≤ r ∧ r < 343+252) ∨
      (595 ≤ r ∧ r < 595+153) ∨
      (748 ≤ r ∧ r < 748+143) ∨
      (891 ≤ r ∧ r < 891+133) := by omega
  rcases hcases with h | h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L9_eq
      (fun i hi => erdos1011_univU10L9_lt hi)
      erdos1011_univU10L9_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L9_eq
      (fun i hi => erdos1011_univU10L9_lt hi)
      erdos1011_univU10L9_complete_343 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L9_eq
      (fun i hi => erdos1011_univU10L9_lt hi)
      erdos1011_univU10L9_complete_595 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L9_eq
      (fun i hi => erdos1011_univU10L9_lt hi)
      erdos1011_univU10L9_complete_748 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L9_eq
      (fun i hi => erdos1011_univU10L9_lt hi)
      erdos1011_univU10L9_complete_891 h (by omega) hj hjr

#print axioms erdos1011_completeU10L9
