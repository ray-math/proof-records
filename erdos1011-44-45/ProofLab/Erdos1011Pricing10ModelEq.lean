import ProofLab.Erdos1011Pricing10Models

/- s=10 별 모델의 의미 접합: `erdos1011ModelU10 idx`가
C5+추가 간선 그래프의 비어 있지 않은 독립집합족과 같고,
추가 간선이 14개이며, 그래프에 삼각형이 없음을
모델 400개 전부에 대해 decide +kernel로 검사한다. -/

/-- 정점 삼중 120개. -/
def erdos1011Triples10 : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,1,7), (0,1,8), (0,1,9), (0,2,3), (0,2,4), (0,2,5),
   (0,2,6), (0,2,7), (0,2,8), (0,2,9), (0,3,4), (0,3,5), (0,3,6), (0,3,7), (0,3,8), (0,3,9), (0,4,5),
   (0,4,6), (0,4,7), (0,4,8), (0,4,9), (0,5,6), (0,5,7), (0,5,8), (0,5,9), (0,6,7), (0,6,8), (0,6,9),
   (0,7,8), (0,7,9), (0,8,9), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,2,7), (1,2,8), (1,2,9), (1,3,4),
   (1,3,5), (1,3,6), (1,3,7), (1,3,8), (1,3,9), (1,4,5), (1,4,6), (1,4,7), (1,4,8), (1,4,9), (1,5,6),
   (1,5,7), (1,5,8), (1,5,9), (1,6,7), (1,6,8), (1,6,9), (1,7,8), (1,7,9), (1,8,9), (2,3,4), (2,3,5),
   (2,3,6), (2,3,7), (2,3,8), (2,3,9), (2,4,5), (2,4,6), (2,4,7), (2,4,8), (2,4,9), (2,5,6), (2,5,7),
   (2,5,8), (2,5,9), (2,6,7), (2,6,8), (2,6,9), (2,7,8), (2,7,9), (2,8,9), (3,4,5), (3,4,6), (3,4,7),
   (3,4,8), (3,4,9), (3,5,6), (3,5,7), (3,5,8), (3,5,9), (3,6,7), (3,6,8), (3,6,9), (3,7,8), (3,7,9),
   (3,8,9), (4,5,6), (4,5,7), (4,5,8), (4,5,9), (4,6,7), (4,6,8), (4,6,9), (4,7,8), (4,7,9), (4,8,9),
   (5,6,7), (5,6,8), (5,6,9), (5,7,8), (5,7,9), (5,8,9), (6,7,8), (6,7,9), (6,8,9), (7,8,9)]

/-- 별 모델 그래프의 인접 판정 (u ≠ v인 경우). -/
def erdos1011Adj10 (idx u v : Nat) : Bool :=
  decide ((u, v) ∈ erdos1011Edges10Univ ∨
    (v, u) ∈ erdos1011Edges10Univ) ||
    (erdos1011ExtraMask10 idx &&&
      erdos1011EdgeBit10 (min u v) (max u v)) != 0

/-- 모델 구간 검사: 지지집합 족이 실제 그래프의 독립집합족과
같고, 추가 간선 14개, 삼각형 없음. -/
def erdos1011CheckModel10EqRange (lo count : Nat) : Bool :=
  (List.range count).all fun k =>
    let idx := lo + k
    decide (erdos1011ModelU10 idx =
      erdos1011IndepMasks 10
        (erdos1011Edges10Univ ++ erdos1011ExtraEdges10 idx)) &&
    (erdos1011ExtraEdges10 idx).length == 14 &&
    erdos1011Triples10.all fun t =>
      !(erdos1011Adj10 idx t.1 t.2.1 &&
        erdos1011Adj10 idx t.2.1 t.2.2 &&
        erdos1011Adj10 idx t.1 t.2.2)


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_0 :
    erdos1011CheckModel10EqRange 0 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_25 :
    erdos1011CheckModel10EqRange 25 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_50 :
    erdos1011CheckModel10EqRange 50 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_75 :
    erdos1011CheckModel10EqRange 75 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_100 :
    erdos1011CheckModel10EqRange 100 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_125 :
    erdos1011CheckModel10EqRange 125 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_150 :
    erdos1011CheckModel10EqRange 150 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_175 :
    erdos1011CheckModel10EqRange 175 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_200 :
    erdos1011CheckModel10EqRange 200 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_225 :
    erdos1011CheckModel10EqRange 225 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_250 :
    erdos1011CheckModel10EqRange 250 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_275 :
    erdos1011CheckModel10EqRange 275 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_300 :
    erdos1011CheckModel10EqRange 300 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_325 :
    erdos1011CheckModel10EqRange 325 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_350 :
    erdos1011CheckModel10EqRange 350 25 = true := by
  decide +kernel


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_model10_eq_batch_375 :
    erdos1011CheckModel10EqRange 375 25 = true := by
  decide +kernel

theorem erdos1011_model10_eq_of_check {lo count idx : Nat}
    (h : erdos1011CheckModel10EqRange lo count = true)
    (hidx : lo ≤ idx ∧ idx < lo + count) :
    erdos1011ModelU10 idx =
        erdos1011IndepMasks 10
          (erdos1011Edges10Univ ++ erdos1011ExtraEdges10 idx) ∧
      (erdos1011ExtraEdges10 idx).length = 14 ∧
      erdos1011Triples10.all (fun t =>
        !(erdos1011Adj10 idx t.1 t.2.1 &&
          erdos1011Adj10 idx t.2.1 t.2.2 &&
          erdos1011Adj10 idx t.1 t.2.2)) = true := by
  unfold erdos1011CheckModel10EqRange at h
  have h1 := erdos1011_all_true h
    (x := idx - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (idx - lo) = idx by omega] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem erdos1011_model10_eq {idx : Nat} (hidx : idx < 400) :
    erdos1011ModelU10 idx =
        erdos1011IndepMasks 10
          (erdos1011Edges10Univ ++ erdos1011ExtraEdges10 idx) ∧
      (erdos1011ExtraEdges10 idx).length = 14 ∧
      erdos1011Triples10.all (fun t =>
        !(erdos1011Adj10 idx t.1 t.2.1 &&
          erdos1011Adj10 idx t.2.1 t.2.2 &&
          erdos1011Adj10 idx t.1 t.2.2)) = true := by
  have hcases : (0 ≤ idx ∧ idx < 0 + 25) ∨
      (25 ≤ idx ∧ idx < 25 + 25) ∨
      (50 ≤ idx ∧ idx < 50 + 25) ∨
      (75 ≤ idx ∧ idx < 75 + 25) ∨
      (100 ≤ idx ∧ idx < 100 + 25) ∨
      (125 ≤ idx ∧ idx < 125 + 25) ∨
      (150 ≤ idx ∧ idx < 150 + 25) ∨
      (175 ≤ idx ∧ idx < 175 + 25) ∨
      (200 ≤ idx ∧ idx < 200 + 25) ∨
      (225 ≤ idx ∧ idx < 225 + 25) ∨
      (250 ≤ idx ∧ idx < 250 + 25) ∨
      (275 ≤ idx ∧ idx < 275 + 25) ∨
      (300 ≤ idx ∧ idx < 300 + 25) ∨
      (325 ≤ idx ∧ idx < 325 + 25) ∨
      (350 ≤ idx ∧ idx < 350 + 25) ∨
      (375 ≤ idx ∧ idx < 375 + 25) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_0 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_25 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_50 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_75 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_100 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_125 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_150 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_175 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_200 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_225 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_250 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_275 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_300 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_325 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_350 h
  · exact erdos1011_model10_eq_of_check erdos1011_model10_eq_batch_375 h
