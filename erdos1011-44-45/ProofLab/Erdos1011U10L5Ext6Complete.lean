import ProofLab.Erdos1011U10L5Ext6Batch0
import ProofLab.Erdos1011U10L5Ext6Batch1
import ProofLab.Erdos1011U10L5Ext6Batch2
import ProofLab.Erdos1011U10L5Ext6Batch3
import ProofLab.Erdos1011U10L5Ext6Batch4
import ProofLab.Erdos1011U10L5Ext6Batch5
import ProofLab.Erdos1011U10L5Ext6Batch6
import ProofLab.Erdos1011U10L5Ext6Batch7
import ProofLab.Erdos1011U10L5Ext6Batch8
import ProofLab.Erdos1011U10L5Ext6Batch9
import ProofLab.Erdos1011U10L5Ext6Batch10
import ProofLab.Erdos1011U10L5Ext6Batch11
import ProofLab.Erdos1011U10L5Ext6HitBatch0
import ProofLab.Erdos1011U10L5Ext6HitBatch1
import ProofLab.Erdos1011U10L5Ext6HitBatch2
import ProofLab.Erdos1011U10L5Ext6HitBatch3
import ProofLab.Erdos1011U10L5Ext6HitBatch4
import ProofLab.Erdos1011U10L5Ext6HitBatch5
import ProofLab.Erdos1011U10L5Ext6HitBatch6
import ProofLab.Erdos1011U10L5Ext6HitBatch7
import ProofLab.Erdos1011U10L5Ext6HitBatch8
import ProofLab.Erdos1011U10L5Ext6HitBatch9
import ProofLab.Erdos1011U10L5Ext6HitBatch10
import ProofLab.Erdos1011U10L5Ext6HitBatch11
import ProofLab.Erdos1011U10L5Ext6HitBatch12
import ProofLab.Erdos1011U10L5Ext6HitBatch13
import ProofLab.Erdos1011U10L5Ext6HitBatch14
import ProofLab.Erdos1011U10L5Ext6HitBatch15
import ProofLab.Erdos1011U10L5Ext6HitBatch16
import ProofLab.Erdos1011U10L5Ext6HitBatch17
import ProofLab.Erdos1011U10L5Ext6HitBatch18
import ProofLab.Erdos1011U10L5Ext6HitBatch19
import ProofLab.Erdos1011U10L5Ext6HitBatch20

/- s=10, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L5Ext6 {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L5Ext6) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L5Ext6 ∨
    (r, j) ∈ erdos1011BadU10L5Ext6 ∨
      erdos1011Row erdos1011UnivU10L5Ext6 r j
        (erdos1011PricesU10L5Ext6 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L5Ext6 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 56 r := by
  have hcases : (0 ≤ r ∧ r < 0+245) ∨
      (245 ≤ r ∧ r < 245+136) ∨
      (381 ≤ r ∧ r < 381+93) ∨
      (474 ≤ r ∧ r < 474+83) ∨
      (557 ≤ r ∧ r < 557+123) ∨
      (680 ≤ r ∧ r < 680+66) ∨
      (746 ≤ r ∧ r < 746+74) ∨
      (820 ≤ r ∧ r < 820+59) ∨
      (879 ≤ r ∧ r < 879+56) ∨
      (935 ≤ r ∧ r < 935+39) ∨
      (974 ≤ r ∧ r < 974+32) ∨
      (1006 ≤ r ∧ r < 1006+18) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_245 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_381 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_474 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_557 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_680 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_746 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_820 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_879 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_935 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_974 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext6_eq
      (fun i hi => erdos1011_univU10L5Ext6_lt hi)
      erdos1011_univU10L5Ext6_complete_1006 h (by omega) hj hjr

/-- 외곽 간선이 6개 이상이면 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU10L5Ext6_mask {m : Nat} (hm : m < 1024)
    (hk : 6 ≤ erdos1011Weight16 m) :
    erdos1011HitDataCheck erdos1011BadDataU10L5Ext6 10 56
      (erdos1011EdgesOfMask erdos1011ExtPairsU10L5Ext6 m) = true := by
  have hcases : (0 ≤ m ∧ m < 0+51) ∨
      (51 ≤ m ∧ m < 51+51) ∨
      (102 ≤ m ∧ m < 102+51) ∨
      (153 ≤ m ∧ m < 153+51) ∨
      (204 ≤ m ∧ m < 204+51) ∨
      (255 ≤ m ∧ m < 255+51) ∨
      (306 ≤ m ∧ m < 306+51) ∨
      (357 ≤ m ∧ m < 357+51) ∨
      (408 ≤ m ∧ m < 408+51) ∨
      (459 ≤ m ∧ m < 459+51) ∨
      (510 ≤ m ∧ m < 510+51) ∨
      (561 ≤ m ∧ m < 561+51) ∨
      (612 ≤ m ∧ m < 612+51) ∨
      (663 ≤ m ∧ m < 663+51) ∨
      (714 ≤ m ∧ m < 714+51) ∨
      (765 ≤ m ∧ m < 765+51) ∨
      (816 ≤ m ∧ m < 816+51) ∨
      (867 ≤ m ∧ m < 867+51) ∨
      (918 ≤ m ∧ m < 918+51) ∨
      (969 ≤ m ∧ m < 969+51) ∨
      (1020 ≤ m ∧ m < 1020+4) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_0 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_51 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_102 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_153 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_204 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_255 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_306 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_357 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_408 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_459 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_510 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_561 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_612 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_663 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_714 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_765 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_816 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_867 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_918 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_969 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext6_mask_1020 h hk

#print axioms erdos1011_completeU10L5Ext6
