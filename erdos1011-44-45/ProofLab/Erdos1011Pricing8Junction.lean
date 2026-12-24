import ProofLab.Erdos1011Pricing8JunctionBatch0
import ProofLab.Erdos1011Pricing8JunctionBatch1
import ProofLab.Erdos1011Pricing8JunctionBatch2
import ProofLab.Erdos1011Pricing8JunctionBatch3

/- s=8 접합 검사의 조립부. 정의는
Erdos1011Pricing8JunctionCommon, 배치 검사는 Batch0..3 참조. -/

theorem erdos1011_junction8_of_check {lo count e : Nat}
    (h : erdos1011Check8JunctionRange lo count = true)
    (he : lo ≤ e ∧ e < lo + count) :
    (erdos1011Popcount8 e != 6 ||
      erdos1011Valid8 e == erdos1011TriangleFree8 e) = true ∧
    (!erdos1011Valid8 e ||
      decide (erdos1011ModelU8 e =
        erdos1011IndepMasks 8
          (erdos1011Edges8Univ ++ erdos1011ExtraEdges8 e))) = true := by
  unfold erdos1011Check8JunctionRange at h
  have h1 := erdos1011_all_true h
    (x := e - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (e - lo) = e by omega] at h1
  simp only [Bool.and_eq_true] at h1
  exact h1

theorem erdos1011_junction8_check {e : Nat} (he : e < 262144) :
    (erdos1011Popcount8 e != 6 ||
      erdos1011Valid8 e == erdos1011TriangleFree8 e) = true ∧
    (!erdos1011Valid8 e ||
      decide (erdos1011ModelU8 e =
        erdos1011IndepMasks 8
          (erdos1011Edges8Univ ++ erdos1011ExtraEdges8 e))) = true := by
  have hcases : (0 ≤ e ∧ e < 0 + 16384) ∨
      (16384 ≤ e ∧ e < 16384 + 16384) ∨
      (32768 ≤ e ∧ e < 32768 + 16384) ∨
      (49152 ≤ e ∧ e < 49152 + 16384) ∨
      (65536 ≤ e ∧ e < 65536 + 16384) ∨
      (81920 ≤ e ∧ e < 81920 + 16384) ∨
      (98304 ≤ e ∧ e < 98304 + 16384) ∨
      (114688 ≤ e ∧ e < 114688 + 16384) ∨
      (131072 ≤ e ∧ e < 131072 + 16384) ∨
      (147456 ≤ e ∧ e < 147456 + 16384) ∨
      (163840 ≤ e ∧ e < 163840 + 16384) ∨
      (180224 ≤ e ∧ e < 180224 + 16384) ∨
      (196608 ≤ e ∧ e < 196608 + 16384) ∨
      (212992 ≤ e ∧ e < 212992 + 16384) ∨
      (229376 ≤ e ∧ e < 229376 + 16384) ∨
      (245760 ≤ e ∧ e < 245760 + 16384) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_0 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_16384 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_32768 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_49152 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_65536 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_81920 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_98304 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_114688 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_131072 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_147456 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_163840 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_180224 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_196608 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_212992 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_229376 h
  · exact erdos1011_junction8_of_check erdos1011_junction8_batch_245760 h

/-- 유효 모델의 지지집합 족은 실제 잔여 그래프(C5+추가 간선)의
비어 있지 않은 독립집합족과 같다. -/
theorem erdos1011_modelU8_eq_indep {e : Nat} (he : e < 262144)
    (hvalid : erdos1011Valid8 e = true) :
    erdos1011ModelU8 e =
      erdos1011IndepMasks 8
        (erdos1011Edges8Univ ++ erdos1011ExtraEdges8 e) := by
  have h := (erdos1011_junction8_check he).2
  rw [hvalid] at h
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h

/-- valid 인코딩의 동등성: 추가 간선 6개 + 삼각형 없음. -/
theorem erdos1011_valid8_iff {e : Nat} (he : e < 262144) :
    erdos1011Valid8 e = true ↔
      erdos1011Popcount8 e = 6 ∧ erdos1011TriangleFree8 e = true := by
  constructor
  · intro hvalid
    have hpop : erdos1011Popcount8 e = 6 := by
      unfold erdos1011Valid8 at hvalid
      simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
      exact hvalid.1
    refine ⟨hpop, ?_⟩
    have h := (erdos1011_junction8_check he).1
    rw [hpop] at h
    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at h
    rw [hvalid] at h
    exact h.symm
  · intro h
    have hcheck := (erdos1011_junction8_check he).1
    rw [h.1] at hcheck
    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hcheck
    rw [h.2] at hcheck
    exact hcheck
