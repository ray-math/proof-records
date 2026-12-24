import ProofLab.Erdos1011U10L5ExtBatch0
import ProofLab.Erdos1011U10L5ExtBatch1
import ProofLab.Erdos1011U10L5ExtBatch2
import ProofLab.Erdos1011U10L5ExtBatch3
import ProofLab.Erdos1011U10L5ExtBatch4
import ProofLab.Erdos1011U10L5ExtBatch5
import ProofLab.Erdos1011U10L5ExtBatch6
import ProofLab.Erdos1011U10L5ExtBatch7

/- s=10, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L5Ext {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L5Ext) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L5Ext ∨
    (r, j) ∈ erdos1011BadU10L5Ext ∨
      erdos1011Row erdos1011UnivU10L5Ext r j
        (erdos1011PricesU10L5Ext (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L5Ext (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 60 r := by
  have hcases : (0 ≤ r ∧ r < 0+372) ∨
      (372 ≤ r ∧ r < 372+127) ∨
      (499 ≤ r ∧ r < 499+195) ∨
      (694 ≤ r ∧ r < 694+87) ∨
      (781 ≤ r ∧ r < 781+109) ∨
      (890 ≤ r ∧ r < 890+70) ∨
      (960 ≤ r ∧ r < 960+44) ∨
      (1004 ≤ r ∧ r < 1004+20) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext_eq
      (fun i hi => erdos1011_univU10L5Ext_lt hi)
      erdos1011_univU10L5Ext_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext_eq
      (fun i hi => erdos1011_univU10L5Ext_lt hi)
      erdos1011_univU10L5Ext_complete_372 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext_eq
      (fun i hi => erdos1011_univU10L5Ext_lt hi)
      erdos1011_univU10L5Ext_complete_499 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext_eq
      (fun i hi => erdos1011_univU10L5Ext_lt hi)
      erdos1011_univU10L5Ext_complete_694 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext_eq
      (fun i hi => erdos1011_univU10L5Ext_lt hi)
      erdos1011_univU10L5Ext_complete_781 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext_eq
      (fun i hi => erdos1011_univU10L5Ext_lt hi)
      erdos1011_univU10L5Ext_complete_890 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext_eq
      (fun i hi => erdos1011_univU10L5Ext_lt hi)
      erdos1011_univU10L5Ext_complete_960 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext_eq
      (fun i hi => erdos1011_univU10L5Ext_lt hi)
      erdos1011_univU10L5Ext_complete_1004 h (by omega) hj hjr

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
/-- 외곽 간선 하나가 있으면 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU10L5Ext_pair :
    ∀ x y : Fin 10, 5 ≤ x.val → x.val < y.val →
      erdos1011HitDataCheck erdos1011BadDataU10L5Ext 10 60
        [(x.val, y.val)] = true := by
  decide +kernel

#print axioms erdos1011_completeU10L5Ext
