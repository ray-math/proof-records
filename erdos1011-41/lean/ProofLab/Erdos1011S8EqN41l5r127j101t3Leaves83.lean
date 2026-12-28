import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 83). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf166 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 35), (21, true, 5), (36, true, 40), (47, true, 35), (91, true, 10), (97, true, 10), (123, true, 15), (128, true, 5), (142, true, 5), (152, true, 1), (171, true, 15), (180, true, 10), (195, true, 30), (203, true, 30), (209, true, 30), (213, true, 30), (215, true, 20), (216, true, 10), (241, true, 1), (256, true, 5), (267, true, 5), (299, true, 1), (315, true, 10), (324, true, 5), (346, true, 1), (360, true, 1), (371, true, 31), (385, true, 1), (396, true, 10), (411, true, 5), (429, true, 1), (479, true, 1), (480, true, 14), (662, true, 45), (663, true, 40), (664, true, 39), (665, true, 45), (666, true, 45), (667, true, 30), (803, true, 5), (822, true, 5), (824, true, 5), (833, true, 10), (835, true, 5), (844, true, 10), (846, true, 5), (877, true, 5), (929, true, 5), (936, true, 5), (958, true, 5), (2379, true, 40), (2381, true, 35), (2382, true, 30), (2383, false, 56), (2384, true, 20), (2385, true, 5), (2386, true, 35), (2387, true, 10), (2388, true, 34), (2389, true, 40)]
    [(1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1260, false, 5), (1268, false, 5), (1272, false, 5), (1284, false, 5), (1285, false, 5), (1286, false, 5), (1316, false, 5), (1317, false, 5), (1348, false, 5), (1349, false, 5)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf167 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 68), (31, true, 68), (36, true, 70), (66, true, 108), (69, true, 108), (91, true, 2), (127, true, 2), (141, true, 2), (154, true, 14), (168, true, 2), (178, true, 2), (195, true, 122), (203, true, 122), (208, true, 134), (209, true, 94), (210, true, 134), (211, true, 82), (213, true, 122), (214, true, 54), (215, true, 232), (229, true, 2), (241, true, 14), (256, true, 2), (266, true, 2), (299, true, 14), (323, true, 2), (345, true, 14), (348, true, 2), (360, true, 14), (370, true, 40), (371, true, 42), (384, true, 68), (392, true, 56), (409, true, 56), (423, true, 54), (428, true, 14), (438, true, 27), (478, true, 7), (662, true, 68), (663, true, 70), (664, true, 70), (665, true, 68), (666, true, 54), (667, true, 68), (767, true, 2), (2379, true, 70), (2381, true, 70), (2382, true, 70), (2383, true, 70), (2384, false, 350)]
    [(102, false, 54), (108, false, 54), (116, false, 54)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
