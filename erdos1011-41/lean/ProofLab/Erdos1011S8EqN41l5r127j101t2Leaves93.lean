import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 93). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf186 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 16), (21, true, 4), (36, true, 16), (66, true, 12), (69, true, 12), (91, true, 4), (96, true, 16), (122, true, 4), (127, true, 16), (168, true, 2), (169, true, 2), (178, true, 16), (195, true, 12), (203, true, 12), (209, true, 6), (210, true, 8), (211, true, 4), (213, true, 12), (215, true, 18), (266, true, 6), (323, true, 6), (365, true, 6), (388, true, 6), (400, true, 6), (409, true, 12), (423, true, 6), (438, true, 3), (662, true, 22), (663, true, 22), (664, true, 20), (665, true, 20), (666, true, 26), (667, true, 6), (803, true, 10), (824, true, 6), (835, true, 6), (846, true, 6), (850, true, 4), (851, true, 6), (955, true, 4), (958, true, 6), (2379, true, 10), (2380, true, 6), (2381, true, 6), (2382, true, 10), (2383, true, 10), (2384, false, 96)]
    [(102, false, 6), (108, false, 6), (116, false, 6), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1260, false, 10), (1261, false, 4), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1272, false, 6), (1284, false, 10), (1285, false, 6), (1286, false, 4), (1288, false, 4), (1316, false, 10), (1317, false, 6), (1318, false, 4), (1320, false, 4), (1348, false, 10), (1349, false, 6), (1350, false, 4), (1352, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf187 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 8), (21, true, 2), (36, true, 6), (91, true, 2), (122, true, 2), (152, true, 6), (168, true, 2), (195, true, 6), (203, true, 6), (206, true, 2), (209, true, 4), (210, true, 2), (213, true, 6), (215, true, 4), (217, true, 2), (239, true, 6), (246, true, 2), (250, true, 2), (256, true, 2), (296, true, 6), (303, true, 2), (307, true, 2), (313, true, 2), (343, true, 6), (357, true, 4), (359, true, 2), (365, true, 12), (377, true, 2), (383, true, 8), (393, true, 2), (423, true, 2), (429, true, 4), (478, true, 3), (662, true, 8), (663, true, 8), (664, true, 2), (665, true, 8), (666, true, 8), (667, true, 6), (696, true, 2), (2379, true, 6), (2380, true, 6), (2381, true, 6), (2382, true, 6), (2383, true, 6), (2384, true, 4), (2385, false, 38)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
