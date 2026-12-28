import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 75). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf150 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 46), (36, true, 24), (39, true, 24), (47, true, 24), (51, true, 24), (66, true, 24), (69, true, 24), (91, true, 24), (123, true, 24), (149, true, 2), (169, true, 22), (171, true, 2), (195, true, 36), (203, true, 36), (207, true, 24), (211, true, 48), (213, true, 36), (215, true, 24), (216, true, 12), (217, true, 12), (239, true, 2), (245, true, 24), (252, true, 24), (259, true, 24), (296, true, 2), (301, true, 24), (309, true, 24), (316, true, 24), (343, true, 2), (359, true, 2), (365, true, 18), (370, true, 8), (374, true, 24), (385, true, 38), (396, true, 26), (411, true, 2), (428, true, 14), (438, true, 1), (459, true, 10), (478, true, 1), (662, true, 48), (663, true, 48), (664, true, 48), (665, true, 48), (666, true, 48), (667, true, 24), (696, true, 24), (2379, true, 24), (2380, true, 24), (2381, false, 162), (2382, true, 24), (2383, false, 252)]
    [(102, false, 12), (108, false, 12), (116, false, 12)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf151 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 40), (21, true, 34), (36, true, 34), (47, true, 26), (66, true, 20), (69, true, 20), (91, true, 10), (96, true, 44), (119, true, 6), (123, true, 10), (127, true, 38), (142, true, 6), (157, true, 6), (164, true, 6), (171, true, 16), (178, true, 44), (195, true, 20), (203, true, 20), (210, true, 30), (213, true, 20), (215, true, 30), (264, true, 6), (266, true, 20), (275, true, 2), (277, true, 4), (308, true, 6), (323, true, 14), (365, true, 10), (374, true, 6), (385, true, 16), (393, true, 4), (396, true, 12), (407, true, 6), (409, true, 30), (423, true, 8), (428, true, 4), (429, true, 4), (438, true, 5), (662, true, 54), (663, true, 48), (664, true, 50), (665, true, 56), (666, true, 58), (667, true, 10), (803, true, 24), (823, true, 6), (824, true, 20), (825, true, 6), (832, true, 6), (835, true, 14), (842, true, 6), (843, true, 6), (844, true, 6), (845, true, 6), (846, true, 20), (847, true, 6), (850, true, 16), (851, true, 14), (955, true, 10), (958, true, 8), (964, true, 6), (2379, true, 20), (2380, true, 10), (2381, false, 100), (2382, true, 20), (2383, true, 20), (2384, false, 230)]
    [(102, false, 10), (108, false, 10), (116, false, 10), (1252, false, 24), (1253, false, 24), (1254, false, 24), (1256, false, 24), (1260, false, 24), (1261, false, 10), (1262, false, 24), (1268, false, 24), (1270, false, 24), (1272, false, 8), (1284, false, 24), (1285, false, 14), (1286, false, 10), (1288, false, 10), (1316, false, 24), (1317, false, 8), (1318, false, 10), (1320, false, 16), (1348, false, 18), (1349, false, 8), (1350, false, 4), (1352, false, 10)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
