import ProofLab.Erdos1011U9L5ExtBatch0
import ProofLab.Erdos1011U9L5ExtBatch1
import ProofLab.Erdos1011U9L5ExtBatch2
import ProofLab.Erdos1011U9L5ExtBatch3

/- s=9, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU9L5Ext {r j : Nat} (hr : r < 512)
    (hj : j ∈ erdos1011UnivU9L5Ext) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU9L5Ext ∨
    (r, j) ∈ erdos1011BadU9L5Ext ∨
      erdos1011Row erdos1011UnivU9L5Ext r j
        (erdos1011PricesU9L5Ext (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU9L5Ext (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 9 44 r := by
  have hcases : (0 ≤ r ∧ r < 0+244) ∨
      (244 ≤ r ∧ r < 244+135) ∨
      (379 ≤ r ∧ r < 379+92) ∨
      (471 ≤ r ∧ r < 471+41) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L5Ext_eq
      (fun i hi => erdos1011_univU9L5Ext_lt hi)
      erdos1011_univU9L5Ext_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L5Ext_eq
      (fun i hi => erdos1011_univU9L5Ext_lt hi)
      erdos1011_univU9L5Ext_complete_244 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L5Ext_eq
      (fun i hi => erdos1011_univU9L5Ext_lt hi)
      erdos1011_univU9L5Ext_complete_379 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L5Ext_eq
      (fun i hi => erdos1011_univU9L5Ext_lt hi)
      erdos1011_univU9L5Ext_complete_471 h (by omega) hj hjr

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
/-- 외곽 간선 하나가 있으면 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU9L5Ext_pair :
    ∀ x y : Fin 9, 5 ≤ x.val → x.val < y.val →
      erdos1011HitDataCheck erdos1011BadDataU9L5Ext 9 44
        [(x.val, y.val)] = true := by
  decide +kernel

#print axioms erdos1011_completeU9L5Ext
