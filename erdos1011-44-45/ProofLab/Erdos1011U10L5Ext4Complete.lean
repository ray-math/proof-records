import ProofLab.Erdos1011U10L5Ext4Batch0
import ProofLab.Erdos1011U10L5Ext4Batch1
import ProofLab.Erdos1011U10L5Ext4Batch2
import ProofLab.Erdos1011U10L5Ext4Batch3
import ProofLab.Erdos1011U10L5Ext4Batch4
import ProofLab.Erdos1011U10L5Ext4Batch5
import ProofLab.Erdos1011U10L5Ext4Batch6
import ProofLab.Erdos1011U10L5Ext4Batch7
import ProofLab.Erdos1011U10L5Ext4HitBatch0
import ProofLab.Erdos1011U10L5Ext4HitBatch1
import ProofLab.Erdos1011U10L5Ext4HitBatch2
import ProofLab.Erdos1011U10L5Ext4HitBatch3
import ProofLab.Erdos1011U10L5Ext4HitBatch4

/- s=10, ℓ=5 universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_completeU10L5Ext4 {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011UnivU10L5Ext4) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011ClassesU10L5Ext4 ∨
    (r, j) ∈ erdos1011BadU10L5Ext4 ∨
      erdos1011Row erdos1011UnivU10L5Ext4 r j
        (erdos1011PricesU10L5Ext4 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011PricesU10L5Ext4 (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound 10 58 r := by
  have hcases : (0 ≤ r ∧ r < 0+372) ∨
      (372 ≤ r ∧ r < 372+127) ∨
      (499 ≤ r ∧ r < 499+195) ∨
      (694 ≤ r ∧ r < 694+88) ∨
      (782 ≤ r ∧ r < 782+108) ∨
      (890 ≤ r ∧ r < 890+70) ∨
      (960 ≤ r ∧ r < 960+44) ∨
      (1004 ≤ r ∧ r < 1004+20) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext4_eq
      (fun i hi => erdos1011_univU10L5Ext4_lt hi)
      erdos1011_univU10L5Ext4_complete_0 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext4_eq
      (fun i hi => erdos1011_univU10L5Ext4_lt hi)
      erdos1011_univU10L5Ext4_complete_372 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext4_eq
      (fun i hi => erdos1011_univU10L5Ext4_lt hi)
      erdos1011_univU10L5Ext4_complete_499 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext4_eq
      (fun i hi => erdos1011_univU10L5Ext4_lt hi)
      erdos1011_univU10L5Ext4_complete_694 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext4_eq
      (fun i hi => erdos1011_univU10L5Ext4_lt hi)
      erdos1011_univU10L5Ext4_complete_782 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext4_eq
      (fun i hi => erdos1011_univU10L5Ext4_lt hi)
      erdos1011_univU10L5Ext4_complete_890 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext4_eq
      (fun i hi => erdos1011_univU10L5Ext4_lt hi)
      erdos1011_univU10L5Ext4_complete_960 h (by omega) hj hjr
  · exact erdos1011_complete_of_univCheck erdos1011_codesU10L5Ext4_eq
      (fun i hi => erdos1011_univU10L5Ext4_lt hi)
      erdos1011_univU10L5Ext4_complete_1004 h (by omega) hj hjr

/-- 외곽 간선이 4개 이상이면 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hitU10L5Ext4_mask {m : Nat} (hm : m < 1024)
    (hk : 4 ≤ erdos1011Weight16 m) :
    erdos1011HitDataCheck erdos1011BadDataU10L5Ext4 10 58
      (erdos1011EdgesOfMask erdos1011ExtPairsU10L5Ext4 m) = true := by
  have hcases : (0 ≤ m ∧ m < 0+216) ∨
      (216 ≤ m ∧ m < 216+216) ∨
      (432 ≤ m ∧ m < 432+216) ∨
      (648 ≤ m ∧ m < 648+216) ∨
      (864 ≤ m ∧ m < 864+160) := by omega
  rcases hcases with h | h | h | h | h
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext4_mask_0 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext4_mask_216 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext4_mask_432 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext4_mask_648 h hk
  · exact erdos1011_hit_of_maskCheck erdos1011_hitU10L5Ext4_mask_864 h hk

#print axioms erdos1011_completeU10L5Ext4
