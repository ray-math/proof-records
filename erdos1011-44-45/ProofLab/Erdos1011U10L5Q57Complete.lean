import ProofLab.Erdos1011U10L5Q57Batch0
import ProofLab.Erdos1011U10L5Q57Batch1
import ProofLab.Erdos1011U10L5Q57Batch2
import ProofLab.Erdos1011U10L5Q57Batch3
import ProofLab.Erdos1011U10L5Q57HitBatch0
import ProofLab.Erdos1011U10L5Q57HitBatch1
import ProofLab.Erdos1011U10L5Q57HitBatch2
import ProofLab.Erdos1011U10L5Q57HitBatch3
import ProofLab.Erdos1011U10L5Q57HitBatch4
import ProofLab.Erdos1011U10L5Q57HitBatch5
import ProofLab.Erdos1011U10L5Q57HitBatch6
import ProofLab.Erdos1011U10L5Q57HitBatch7
import ProofLab.Erdos1011U10L5Q57HitBatch8
import ProofLab.Erdos1011U10L5Q57HitBatch9
import ProofLab.Erdos1011U10L5Q57HitBatch10
import ProofLab.Erdos1011U10L5Q57HitBatch11
import ProofLab.Erdos1011U10L5Q57HitBatch12
import ProofLab.Erdos1011U10L5Q57HitBatch13
import ProofLab.Erdos1011U10L5Q57HitBatch14
import ProofLab.Erdos1011U10L5Q57HitBatch15
import ProofLab.Erdos1011U10L5Q57HitBatch16
import ProofLab.Erdos1011U10L5Q57HitBatch17
import ProofLab.Erdos1011U10L5Q57HitBatch18
import ProofLab.Erdos1011U10L5Q57HitBatch19


/- s=10, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L5Q57 {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L5Q57) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L5Q57 ∨
    (r, j) ∈ erdos1011BadU10L5Q57 ∨
      erdos1011Row erdos1011UnivU10L5Q57 r j
        (erdos1011PricesU10L5Q57 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L5Q57 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 57 r := by
  have hcases : (0 ≤ r ∧ r < 0+498) ∨
      (498 ≤ r ∧ r < 498+270) ∨
      (768 ≤ r ∧ r < 768+192) ∨
      (960 ≤ r ∧ r < 960+64) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q57_eq
      (fun i hi => erdos1011_univU10L5Q57_lt hi)
      erdos1011_univU10L5Q57_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q57_eq
      (fun i hi => erdos1011_univU10L5Q57_lt hi)
      erdos1011_univU10L5Q57_complete_498 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q57_eq
      (fun i hi => erdos1011_univU10L5Q57_lt hi)
      erdos1011_univU10L5Q57_complete_768 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Q57_eq
      (fun i hi => erdos1011_univU10L5Q57_lt hi)
      erdos1011_univU10L5Q57_complete_960 h (by omega) hj hjr

/-- 교차 간선이 10개 이상인 배정은 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU10L5Q57_assign {code : Nat}
    (hm : code < 161051)
    (hk : 10 ≤ erdos1011AssignWeight erdos1011OptsU10L5Q57
      5 code)
    (hdisj : erdos1011AssignHasDisjoint erdos1011OptsU10L5Q57 5 code = true) :
    erdos1011HitDataCheck erdos1011BadDataU10L5Q57 10 57
      (erdos1011AssignEdges erdos1011OptsU10L5Q57 5 5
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
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_0 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_8192 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_16384 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_24576 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_32768 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_40960 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_49152 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_57344 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_65536 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_73728 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_81920 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_90112 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_98304 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_106496 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_114688 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_122880 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_131072 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_139264 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_147456 h hk hdisj
  · exact erdos1011_hit_of_assignDisjointCheck erdos1011_hitU10L5Q57_assign_155648 h hk hdisj

#print axioms erdos1011_completeU10L5Q57
