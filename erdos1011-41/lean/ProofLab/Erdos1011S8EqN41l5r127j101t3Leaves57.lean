import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 57). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf114 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 40), (21, true, 56), (36, true, 46), (47, true, 46), (66, true, 20), (69, true, 20), (86, true, 36), (96, true, 30), (117, true, 36), (127, true, 30), (160, true, 36), (178, true, 30), (195, true, 20), (203, true, 20), (211, true, 30), (213, true, 20), (215, true, 36), (229, true, 6), (246, true, 6), (248, true, 26), (256, true, 4), (260, true, 2), (266, true, 26), (286, true, 4), (288, true, 2), (301, true, 6), (305, true, 26), (315, true, 6), (323, true, 26), (349, true, 6), (368, true, 8), (370, true, 2), (374, true, 6), (385, true, 36), (396, true, 16), (409, true, 36), (423, true, 2), (429, true, 8), (438, true, 5), (662, true, 40), (663, true, 40), (664, true, 76), (665, true, 76), (666, true, 76), (667, true, 10), (800, true, 6), (803, true, 20), (821, true, 20), (824, true, 20), (832, true, 20), (835, true, 20), (843, true, 20), (846, true, 20), (850, true, 20), (851, true, 10), (981, true, 10), (982, true, 20), (2379, false, 150), (2380, true, 26), (2381, true, 30), (2382, true, 10), (2383, true, 46), (2384, false, 106), (2385, false, 224)]
    [(102, false, 10), (108, false, 10), (116, false, 10), (1252, false, 20), (1253, false, 20), (1254, false, 20), (1256, false, 20), (1260, false, 20), (1261, false, 10), (1262, false, 20), (1268, false, 20), (1270, false, 10), (1284, false, 20), (1288, false, 20), (1316, false, 20), (1320, false, 20), (1348, false, 20), (1352, false, 20)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf115 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (36, true, 6), (47, true, 6), (91, true, 4), (122, true, 4), (153, true, 6), (169, true, 2), (171, true, 2), (195, true, 6), (203, true, 6), (205, true, 4), (209, true, 6), (213, true, 6), (215, true, 2), (217, true, 4), (241, true, 6), (246, true, 4), (248, true, 4), (256, true, 2), (260, true, 2), (298, true, 6), (301, true, 4), (305, true, 4), (315, true, 4), (346, true, 6), (357, true, 6), (368, true, 12), (374, true, 4), (385, true, 10), (396, true, 4), (423, true, 6), (478, true, 3), (662, true, 10), (663, true, 10), (664, true, 10), (665, true, 4), (666, true, 10), (667, true, 6), (696, true, 4), (2379, false, 6), (2380, true, 6), (2381, true, 4), (2382, true, 6), (2383, true, 6), (2384, false, 28), (2385, true, 8), (2386, false, 30)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
