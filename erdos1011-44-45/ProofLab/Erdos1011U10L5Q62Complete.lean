import ProofLab.Erdos1011U10L5Q62Batch0
import ProofLab.Erdos1011U10L5Q62Batch1
import ProofLab.Erdos1011U10L5Q62Batch2
import ProofLab.Erdos1011U10L5Q62Batch3
import ProofLab.Erdos1011U10L5Q62Batch4
import ProofLab.Erdos1011U10L5Q62Batch5
import ProofLab.Erdos1011U10L5Q62Batch6
import ProofLab.Erdos1011U10L5Q62Batch7
import ProofLab.Erdos1011U10L5Q62HitBatch0
import ProofLab.Erdos1011U10L5Q62HitBatch1
import ProofLab.Erdos1011U10L5Q62HitBatch2
import ProofLab.Erdos1011U10L5Q62HitBatch3
import ProofLab.Erdos1011U10L5Q62HitBatch4
import ProofLab.Erdos1011U10L5Q62HitBatch5
import ProofLab.Erdos1011U10L5Q62HitBatch6
import ProofLab.Erdos1011U10L5Q62HitBatch7
import ProofLab.Erdos1011U10L5Q62HitBatch8
import ProofLab.Erdos1011U10L5Q62HitBatch9
import ProofLab.Erdos1011U10L5Q62HitBatch10
import ProofLab.Erdos1011U10L5Q62HitBatch11
import ProofLab.Erdos1011U10L5Q62HitBatch12
import ProofLab.Erdos1011U10L5Q62HitBatch13
import ProofLab.Erdos1011U10L5Q62HitBatch14
import ProofLab.Erdos1011U10L5Q62HitBatch15
import ProofLab.Erdos1011U10L5Q62HitBatch16
import ProofLab.Erdos1011U10L5Q62HitBatch17
import ProofLab.Erdos1011U10L5Q62HitBatch18
import ProofLab.Erdos1011U10L5Q62HitBatch19


/- s=10, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L5Q62 {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L5Q62) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L5Q62 ∨
    (r, j) ∈ erdos1011BadU10L5Q62 ∨
      erdos1011Row erdos1011UnivU10L5Q62 r j
        (erdos1011PricesU10L5Q62 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L5Q62 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 62 r := by
  have hcases : (0 ≤ r ∧ r < 0+372) ∨
      (372 ≤ r ∧ r < 372+127) ∨
      (499 ≤ r ∧ r < 499+195) ∨
      (694 ≤ r ∧ r < 694+87) ∨
      (781 ≤ r ∧ r < 781+109) ∨
      (890 ≤ r ∧ r < 890+70) ∨
      (960 ≤ r ∧ r < 960+44) ∨
      (1004 ≤ r ∧ r < 1004+20) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q62_eq
      (fun i hi => erdos1011_univU10L5Q62_lt hi)
      erdos1011_univU10L5Q62_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q62_eq
      (fun i hi => erdos1011_univU10L5Q62_lt hi)
      erdos1011_univU10L5Q62_complete_372 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q62_eq
      (fun i hi => erdos1011_univU10L5Q62_lt hi)
      erdos1011_univU10L5Q62_complete_499 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q62_eq
      (fun i hi => erdos1011_univU10L5Q62_lt hi)
      erdos1011_univU10L5Q62_complete_694 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q62_eq
      (fun i hi => erdos1011_univU10L5Q62_lt hi)
      erdos1011_univU10L5Q62_complete_781 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q62_eq
      (fun i hi => erdos1011_univU10L5Q62_lt hi)
      erdos1011_univU10L5Q62_complete_890 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q62_eq
      (fun i hi => erdos1011_univU10L5Q62_lt hi)
      erdos1011_univU10L5Q62_complete_960 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q62_eq
      (fun i hi => erdos1011_univU10L5Q62_lt hi)
      erdos1011_univU10L5Q62_complete_1004 h (by omega) hj hjr

/-- 교차 간선이 10개 이상인 배정은 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU10L5Q62_assign {code : Nat}
    (hm : code < 161051)
    (hk : 10 ≤ erdos1011AssignWeight erdos1011OptsU10L5Q62
      5 code) :
    erdos1011HitDataCheck erdos1011BadDataU10L5Q62 10 62
      (erdos1011AssignEdges erdos1011OptsU10L5Q62 5 5
        code) = true := by
  have hcases : (0 ≤ code ∧ code < 0+8192) ∨
      (8192 ≤ code ∧ code < 8192+8192) ∨
      (16384 ≤ code ∧ code < 16384+8192) ∨
      (24576 ≤ code ∧ code < 24576+8192) ∨
      (32768 ≤ code ∧ code < 32768+8192) ∨
      (40960 ≤ code ∧ code < 40960+8192) ∨
      (49152 ≤ code ∧ code < 49152+8192) ∨
      (57344 ≤ code ∧ code < 57344+8192) ∨
      (65536 ≤ code ∧ code < 65536+8192) ∨
      (73728 ≤ code ∧ code < 73728+8192) ∨
      (81920 ≤ code ∧ code < 81920+8192) ∨
      (90112 ≤ code ∧ code < 90112+8192) ∨
      (98304 ≤ code ∧ code < 98304+8192) ∨
      (106496 ≤ code ∧ code < 106496+8192) ∨
      (114688 ≤ code ∧ code < 114688+8192) ∨
      (122880 ≤ code ∧ code < 122880+8192) ∨
      (131072 ≤ code ∧ code < 131072+8192) ∨
      (139264 ≤ code ∧ code < 139264+8192) ∨
      (147456 ≤ code ∧ code < 147456+8192) ∨
      (155648 ≤ code ∧ code < 155648+5403) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_0 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_8192 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_16384 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_24576 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_32768 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_40960 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_49152 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_57344 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_65536 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_73728 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_81920 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_90112 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_98304 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_106496 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_114688 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_122880 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_131072 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_139264 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_147456 h hk
  · exact erdos1011_hit_of_assignCheck erdos1011_hitU10L5Q62_assign_155648 h hk

#print axioms erdos1011_completeU10L5Q62
