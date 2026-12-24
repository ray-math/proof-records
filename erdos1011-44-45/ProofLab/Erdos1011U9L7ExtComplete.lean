import ProofLab.Erdos1011U9L7ExtBatch0
import ProofLab.Erdos1011U9L7ExtBatch1
import ProofLab.Erdos1011U9L7ExtBatch2
import ProofLab.Erdos1011U9L7ExtBatch3

/- s=9, ℓ=7 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU9L7Ext {r j : Nat} (hr : r < 512)
    (hj : j ∈ erdos1011UnivU9L7Ext) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU9L7Ext ∨
    (r, j) ∈ erdos1011BadU9L7Ext ∨
      erdos1011Row erdos1011UnivU9L7Ext r j
        (erdos1011PricesU9L7Ext (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU9L7Ext (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 9 40 r := by
  have hcases : (0 ≤ r ∧ r < 0+230) ∨
      (230 ≤ r ∧ r < 230+144) ∨
      (374 ≤ r ∧ r < 374+85) ∨
      (459 ≤ r ∧ r < 459+53) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L7Ext_eq
      (fun i hi => erdos1011_univU9L7Ext_lt hi)
      erdos1011_univU9L7Ext_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L7Ext_eq
      (fun i hi => erdos1011_univU9L7Ext_lt hi)
      erdos1011_univU9L7Ext_complete_230 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L7Ext_eq
      (fun i hi => erdos1011_univU9L7Ext_lt hi)
      erdos1011_univU9L7Ext_complete_374 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU9L7Ext_eq
      (fun i hi => erdos1011_univU9L7Ext_lt hi)
      erdos1011_univU9L7Ext_complete_459 h (by omega) hj hjr

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
/-- 외곽 간선 하나가 있으면 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU9L7Ext_pair :
    ∀ x y : Fin 9, 7 ≤ x.val → x.val < y.val →
      erdos1011HitDataCheck erdos1011BadDataU9L7Ext 9 40
        [(x.val, y.val)] = true := by
  decide +kernel

#print axioms erdos1011_completeU9L7Ext
