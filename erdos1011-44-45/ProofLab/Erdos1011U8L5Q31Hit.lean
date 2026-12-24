import ProofLab.Erdos1011U8L5Q31HitBatch0
import ProofLab.Erdos1011U8L5Q31HitBatch1
import ProofLab.Erdos1011U8L5Q31HitBatch2
import ProofLab.Erdos1011U8L5Q31HitBatch3
import ProofLab.Erdos1011U8L5Q31HitBatch4
import ProofLab.Erdos1011U8L5Q31HitBatch5
import ProofLab.Erdos1011U8L5Q31HitBatch6
import ProofLab.Erdos1011U8L5Q31HitBatch7
import ProofLab.Erdos1011U8L5Q31HitBatch8
import ProofLab.Erdos1011U8L5Q31HitBatch9
import ProofLab.Erdos1011U8L5Q31HitBatch10
import ProofLab.Erdos1011U8L5Q31HitBatch11
import ProofLab.Erdos1011U8L5Q31HitBatch12
import ProofLab.Erdos1011U8L5Q31HitBatch13
import ProofLab.Erdos1011U8L5Q31HitBatch14
import ProofLab.Erdos1011U8L5Q31HitBatch15

/- s=8, ℓ=5, e=11 모델 q=31 hit 조립: 유효 모델 마스크마다
두 가격표 중 하나가 나쁜 행을 전부 hit한다. -/

theorem erdos1011_q31_hit {m : Nat} (hm : m < 262144)
    (hvalid : erdos1011Valid8 m = true) :
    erdos1011HitDataCheck erdos1011BadDataU8L5Q31A 8 31
        (erdos1011EdgesOfMask erdos1011Possible8 m) = true ∨
    erdos1011HitDataCheck erdos1011BadDataU8L5Q31B 8 31
        (erdos1011EdgesOfMask erdos1011Possible8 m) = true := by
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
  · have h1 := erdos1011_all_true erdos1011_q31_hit_0
      (x := m - 0) (List.mem_range.mpr (by omega))
    rw [show 0 + (m - 0) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_16384
      (x := m - 16384) (List.mem_range.mpr (by omega))
    rw [show 16384 + (m - 16384) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_32768
      (x := m - 32768) (List.mem_range.mpr (by omega))
    rw [show 32768 + (m - 32768) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_49152
      (x := m - 49152) (List.mem_range.mpr (by omega))
    rw [show 49152 + (m - 49152) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_65536
      (x := m - 65536) (List.mem_range.mpr (by omega))
    rw [show 65536 + (m - 65536) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_81920
      (x := m - 81920) (List.mem_range.mpr (by omega))
    rw [show 81920 + (m - 81920) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_98304
      (x := m - 98304) (List.mem_range.mpr (by omega))
    rw [show 98304 + (m - 98304) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_114688
      (x := m - 114688) (List.mem_range.mpr (by omega))
    rw [show 114688 + (m - 114688) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_131072
      (x := m - 131072) (List.mem_range.mpr (by omega))
    rw [show 131072 + (m - 131072) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_147456
      (x := m - 147456) (List.mem_range.mpr (by omega))
    rw [show 147456 + (m - 147456) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_163840
      (x := m - 163840) (List.mem_range.mpr (by omega))
    rw [show 163840 + (m - 163840) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_180224
      (x := m - 180224) (List.mem_range.mpr (by omega))
    rw [show 180224 + (m - 180224) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_196608
      (x := m - 196608) (List.mem_range.mpr (by omega))
    rw [show 196608 + (m - 196608) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_212992
      (x := m - 212992) (List.mem_range.mpr (by omega))
    rw [show 212992 + (m - 212992) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_229376
      (x := m - 229376) (List.mem_range.mpr (by omega))
    rw [show 229376 + (m - 229376) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
  · have h1 := erdos1011_all_true erdos1011_q31_hit_245760
      (x := m - 245760) (List.mem_range.mpr (by omega))
    rw [show 245760 + (m - 245760) = m by omega] at h1
    simp only [] at h1
    rw [hvalid] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    exact h1
