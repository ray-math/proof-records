import ProofLab.Erdos1011U10L7Q58Batch0
import ProofLab.Erdos1011U10L7Q58Batch1
import ProofLab.Erdos1011U10L7Q58Batch2
import ProofLab.Erdos1011U10L7Q58Batch3
import ProofLab.Erdos1011U10L7Q58Batch4
import ProofLab.Erdos1011U10L7Q58Batch5
import ProofLab.Erdos1011U10L7Q58HitBatch0
import ProofLab.Erdos1011U10L7Q58HitBatch1
import ProofLab.Erdos1011U10L7Q58HitBatch2


/- s=10, ℓ=7 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L7Q58 {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L7Q58) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L7Q58 ∨
    (r, j) ∈ erdos1011BadU10L7Q58 ∨
      erdos1011Row erdos1011UnivU10L7Q58 r j
        (erdos1011PricesU10L7Q58 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L7Q58 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 58 r := by
  have hcases : (0 ≤ r ∧ r < 0+364) ∨
      (364 ≤ r ∧ r < 364+145) ∨
      (509 ≤ r ∧ r < 509+214) ∨
      (723 ≤ r ∧ r < 723+135) ∨
      (858 ≤ r ∧ r < 858+94) ∨
      (952 ≤ r ∧ r < 952+72) := by omega
  rcases hcases with h | h | h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7Q58_eq
      (fun i hi => erdos1011_univU10L7Q58_lt hi)
      erdos1011_univU10L7Q58_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7Q58_eq
      (fun i hi => erdos1011_univU10L7Q58_lt hi)
      erdos1011_univU10L7Q58_complete_364 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7Q58_eq
      (fun i hi => erdos1011_univU10L7Q58_lt hi)
      erdos1011_univU10L7Q58_complete_509 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7Q58_eq
      (fun i hi => erdos1011_univU10L7Q58_lt hi)
      erdos1011_univU10L7Q58_complete_723 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7Q58_eq
      (fun i hi => erdos1011_univU10L7Q58_lt hi)
      erdos1011_univU10L7Q58_complete_858 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L7Q58_eq
      (fun i hi => erdos1011_univU10L7Q58_lt hi)
      erdos1011_univU10L7Q58_complete_952 h (by omega) hj hjr

/-- 교차 간선이 9개 이상인 배정은 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU10L7Q58_assign {code : Nat}
    (hm : code < 24389)
    (hk : 9 ≤ erdos1011AssignWeight erdos1011OptsU10L7Q58
      3 code) :
    erdos1011HitDataCheck erdos1011BadDataU10L7Q58 10 58
      (erdos1011AssignEdges erdos1011OptsU10L7Q58 7 3
        code) = true := by
  have hcases : (0 ≤ code ∧ code < 0+8192) ∨
      (8192 ≤ code ∧ code < 8192+8192) ∨
      (16384 ≤ code ∧ code < 16384+8005) := by omega
  rcases hcases with h | h | h
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L7Q58_assign_0 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L7Q58_assign_8192 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L7Q58_assign_16384 h hk

#print axioms erdos1011_completeU10L7Q58
