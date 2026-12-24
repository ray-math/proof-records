import ProofLab.Erdos1011U8L5Q32Batch0
import ProofLab.Erdos1011U8L5Q32Batch1
import ProofLab.Erdos1011U8L5Q32Batch2
import ProofLab.Erdos1011U8L5Q32Batch3
import ProofLab.Erdos1011U8L5Q32HitBatch0
import ProofLab.Erdos1011U8L5Q32HitBatch1
import ProofLab.Erdos1011U8L5Q32HitBatch2
import ProofLab.Erdos1011U8L5Q32HitBatch3
import ProofLab.Erdos1011U8L5Q32HitBatch4
import ProofLab.Erdos1011U8L5Q32HitBatch5
import ProofLab.Erdos1011U8L5Q32HitBatch6
import ProofLab.Erdos1011U8L5Q32HitBatch7
import ProofLab.Erdos1011U8L5Q32HitBatch8
import ProofLab.Erdos1011U8L5Q32HitBatch9
import ProofLab.Erdos1011U8L5Q32HitBatch10
import ProofLab.Erdos1011U8L5Q32HitBatch11
import ProofLab.Erdos1011U8L5Q32HitBatch12
import ProofLab.Erdos1011U8L5Q32HitBatch13
import ProofLab.Erdos1011U8L5Q32HitBatch14
import ProofLab.Erdos1011U8L5Q32HitBatch15
import ProofLab.Erdos1011Pricing8JunctionCommon

/- s=8, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU8L5Q32 {r j : Nat} (hr : r < 256)
    (hj : j ∈ erdos1011UnivU8L5Q32) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU8L5Q32 ∨
    (r, j) ∈ erdos1011BadU8L5Q32 ∨
      erdos1011Row erdos1011UnivU8L5Q32 r j
        (erdos1011PricesU8L5Q32 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU8L5Q32 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 8 32 r := by
  have hcases : (0 ≤ r ∧ r < 0+126) ∨
      (126 ≤ r ∧ r < 126+80) ∨
      (206 ≤ r ∧ r < 206+33) ∨
      (239 ≤ r ∧ r < 239+17) := by omega
  rcases hcases with h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5Q32_eq
      (fun i hi => erdos1011_univU8L5Q32_lt hi)
      erdos1011_univU8L5Q32_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5Q32_eq
      (fun i hi => erdos1011_univU8L5Q32_lt hi)
      erdos1011_univU8L5Q32_complete_126 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5Q32_eq
      (fun i hi => erdos1011_univU8L5Q32_lt hi)
      erdos1011_univU8L5Q32_complete_206 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU8L5Q32_eq
      (fun i hi => erdos1011_univU8L5Q32_lt hi)
      erdos1011_univU8L5Q32_complete_239 h (by omega) hj hjr

/-- 외곽 간선이 5개 이상이면 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU8L5Q32_mask {m : Nat} (hm : m < 262144)
    (hk : erdos1011Popcount18 m = 5)
    (htri : erdos1011TriangleFree8 m = true) :
    erdos1011HitDataCheck erdos1011BadDataU8L5Q32 8 32
      (erdos1011EdgesOfMask erdos1011ExtPairsU8L5Q32 m) = true := by
  have hcases : (0 ≤ m ∧ m < 0+16384) ∨
      (16384 ≤ m ∧ m < 16384+16384) ∨
      (32768 ≤ m ∧ m < 32768+16384) ∨
      (49152 ≤ m ∧ m < 49152+16384) ∨
      (65536 ≤ m ∧ m < 65536+16384) ∨
      (81920 ≤ m ∧ m < 81920+16384) ∨
      (98304 ≤ m ∧ m < 98304+16384) ∨
      (114688 ≤ m ∧ m < 114688+16384) ∨
      (131072 ≤ m ∧ m < 131072+16384) ∨
      (147456 ≤ m ∧ m < 147456+16384) ∨
      (163840 ≤ m ∧ m < 163840+16384) ∨
      (180224 ≤ m ∧ m < 180224+16384) ∨
      (196608 ≤ m ∧ m < 196608+16384) ∨
      (212992 ≤ m ∧ m < 212992+16384) ∨
      (229376 ≤ m ∧ m < 229376+16384) ∨
      (245760 ≤ m ∧ m < 245760+16384) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_0 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_16384 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_32768 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_49152 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_65536 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_81920 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_98304 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_114688 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_131072 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_147456 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_163840 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_180224 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_196608 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_212992 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_229376 h hk htri
  · exact erdos1011_hit_of_maskTriCheck erdos1011_hitU8L5Q32_mask_245760 h hk htri

#print axioms erdos1011_completeU8L5Q32
