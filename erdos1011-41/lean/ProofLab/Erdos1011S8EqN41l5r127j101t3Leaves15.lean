import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 15). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 274), (31, true, 154), (36, true, 454), (46, true, 304), (66, true, 300), (69, true, 300), (86, true, 150), (96, true, 270), (117, true, 120), (127, true, 300), (141, true, 30), (152, true, 8), (156, true, 30), (163, true, 154), (170, true, 30), (178, true, 300), (189, true, 4), (195, true, 304), (203, true, 304), (205, true, 30), (209, true, 274), (210, true, 90), (211, true, 90), (213, true, 304), (215, true, 454), (229, true, 60), (242, true, 8), (244, true, 60), (248, true, 184), (258, true, 60), (266, true, 180), (278, true, 4), (288, true, 30), (299, true, 8), (303, true, 30), (305, true, 154), (317, true, 30), (323, true, 180), (333, true, 4), (345, true, 8), (348, true, 64), (359, true, 8), (370, true, 126), (371, true, 36), (373, true, 64), (384, true, 338), (395, true, 214), (403, true, 4), (409, true, 334), (425, true, 108), (429, true, 50), (438, true, 73), (457, true, 4), (662, true, 424), (663, true, 454), (664, true, 416), (665, true, 394), (666, true, 544), (667, true, 154), (778, true, 30), (803, true, 120), (817, true, 30), (820, true, 30), (821, true, 150), (822, true, 30), (824, true, 150), (832, true, 120), (835, true, 150), (839, true, 30), (842, true, 30), (843, true, 150), (844, true, 30), (846, true, 150), (850, true, 120), (959, true, 120), (975, true, 30), (982, true, 120), (2379, false, 484), (2380, true, 184), (2382, false, 1100), (2383, true, 304), (2384, true, 154), (2385, false, 2318)]
    [(102, false, 150), (108, false, 150), (116, false, 150), (1252, false, 120), (1253, false, 120), (1254, false, 120), (1256, false, 120), (1260, false, 120), (1262, false, 120), (1268, false, 120), (1270, false, 90), (1284, false, 120), (1288, false, 120), (1316, false, 120), (1320, false, 120), (1348, false, 120), (1352, false, 120)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (36, true, 2), (46, true, 2), (50, true, 2), (66, true, 4), (69, true, 4), (91, true, 2), (122, true, 2), (170, true, 2), (195, true, 4), (203, true, 4), (205, true, 2), (208, true, 2), (211, true, 8), (213, true, 4), (214, true, 2), (215, true, 2), (216, true, 4), (217, true, 2), (244, true, 2), (251, true, 2), (259, true, 2), (302, true, 2), (309, true, 2), (316, true, 2), (371, true, 2), (375, true, 2), (386, true, 4), (395, true, 4), (414, true, 2), (425, true, 2), (438, true, 1), (662, true, 4), (663, true, 4), (664, true, 4), (665, true, 4), (666, true, 4), (667, true, 2), (696, true, 2), (2380, true, 2), (2382, false, 12), (2383, true, 2), (2384, true, 2), (2386, false, 2), (2387, false, 24)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
