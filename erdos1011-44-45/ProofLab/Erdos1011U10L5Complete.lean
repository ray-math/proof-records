import ProofLab.Erdos1011U10L5Batch0
import ProofLab.Erdos1011U10L5Batch1
import ProofLab.Erdos1011U10L5Batch2
import ProofLab.Erdos1011U10L5Batch3
import ProofLab.Erdos1011U10L5Batch4
import ProofLab.Erdos1011U10L5Batch5

/- s=10, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L5 {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L5) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L5 ∨
    (r, j) ∈ erdos1011BadU10L5 ∨
      erdos1011Row erdos1011UnivU10L5 r j
        (erdos1011PricesU10L5 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L5 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 63 r := by
  have hcases : (0 ≤ r ∧ r < 0+371) ∨
      (371 ≤ r ∧ r < 371+163) ∨
      (534 ≤ r ∧ r < 534+212) ∨
      (746 ≤ r ∧ r < 746+137) ∨
      (883 ≤ r ∧ r < 883+98) ∨
      (981 ≤ r ∧ r < 981+43) := by omega
  rcases hcases with h | h | h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5_eq
      (fun i hi => erdos1011_univU10L5_lt hi)
      erdos1011_univU10L5_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5_eq
      (fun i hi => erdos1011_univU10L5_lt hi)
      erdos1011_univU10L5_complete_371 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5_eq
      (fun i hi => erdos1011_univU10L5_lt hi)
      erdos1011_univU10L5_complete_534 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5_eq
      (fun i hi => erdos1011_univU10L5_lt hi)
      erdos1011_univU10L5_complete_746 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5_eq
      (fun i hi => erdos1011_univU10L5_lt hi)
      erdos1011_univU10L5_complete_883 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5_eq
      (fun i hi => erdos1011_univU10L5_lt hi)
      erdos1011_univU10L5_complete_981 h (by omega) hj hjr

#print axioms erdos1011_completeU10L5
