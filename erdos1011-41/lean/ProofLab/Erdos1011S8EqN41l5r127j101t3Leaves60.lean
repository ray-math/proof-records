import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 60). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf120 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 44), (31, true, 40), (36, true, 42), (66, true, 72), (69, true, 72), (86, true, 2), (96, true, 4), (117, true, 2), (127, true, 4), (152, true, 6), (160, true, 4), (178, true, 4), (189, true, 2), (195, true, 76), (203, true, 76), (208, true, 84), (209, true, 58), (210, true, 86), (211, true, 52), (213, true, 76), (214, true, 34), (215, true, 146), (242, true, 6), (248, true, 4), (266, true, 2), (278, true, 2), (299, true, 6), (305, true, 4), (323, true, 2), (332, true, 2), (345, true, 6), (348, true, 2), (359, true, 6), (368, true, 28), (370, true, 18), (377, true, 2), (380, true, 44), (392, true, 38), (407, true, 2), (409, true, 40), (423, true, 10), (429, true, 32), (438, true, 17), (457, true, 2), (478, true, 1), (662, true, 44), (663, true, 44), (664, true, 40), (665, true, 46), (666, true, 46), (667, true, 40), (803, true, 2), (821, true, 2), (824, true, 2), (832, true, 2), (835, true, 2), (843, true, 2), (846, true, 2), (850, true, 2), (851, true, 2), (982, true, 2), (2379, false, 20), (2380, true, 40), (2382, true, 40), (2383, true, 42), (2384, true, 40), (2385, false, 240)]
    [(102, false, 36), (108, false, 36), (116, false, 36), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1288, false, 2), (1316, false, 2), (1320, false, 2), (1348, false, 2), (1352, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf121 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 50), (11, true, 12), (36, true, 30), (54, true, 30), (66, true, 24), (69, true, 24), (97, true, 20), (128, true, 20), (153, true, 6), (179, true, 10), (180, true, 10), (195, true, 42), (203, true, 42), (208, true, 6), (209, true, 32), (210, true, 14), (211, true, 14), (213, true, 42), (217, true, 54), (221, true, 20), (242, true, 6), (263, true, 20), (270, true, 20), (277, true, 20), (298, true, 6), (320, true, 20), (327, true, 20), (334, true, 20), (345, true, 6), (359, true, 6), (368, true, 24), (370, true, 12), (380, true, 18), (404, true, 20), (415, true, 20), (426, true, 38), (459, true, 12), (478, true, 3), (662, true, 50), (663, true, 50), (664, true, 50), (665, true, 44), (666, true, 50), (667, true, 18), (669, true, 20), (2380, true, 30), (2382, true, 30), (2383, true, 30), (2384, true, 30), (2385, true, 6), (2386, false, 314)]
    [(102, false, 12), (108, false, 12), (116, false, 12)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
