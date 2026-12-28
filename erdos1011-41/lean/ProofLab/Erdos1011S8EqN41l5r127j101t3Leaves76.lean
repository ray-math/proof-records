import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 76). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf152 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 2), (21, true, 6), (36, true, 7), (46, true, 7), (47, true, 7), (98, true, 3), (102, true, 1), (119, true, 1), (123, true, 1), (128, true, 2), (142, true, 2), (157, true, 1), (164, true, 1), (171, true, 2), (174, true, 1), (181, true, 4), (188, true, 1), (195, true, 6), (203, true, 6), (209, true, 3), (210, true, 2), (211, true, 1), (213, true, 6), (215, true, 4), (217, true, 2), (269, true, 2), (276, true, 1), (308, true, 1), (324, true, 1), (349, true, 1), (362, true, 6), (374, true, 1), (385, true, 1), (396, true, 1), (402, true, 1), (413, true, 3), (424, true, 1), (480, true, 3), (662, true, 10), (663, true, 8), (664, true, 8), (665, true, 8), (666, true, 8), (667, true, 6), (803, true, 1), (824, true, 2), (825, true, 1), (832, true, 1), (835, true, 1), (839, true, 1), (842, true, 1), (843, true, 1), (844, true, 1), (845, true, 1), (846, true, 3), (847, true, 1), (850, true, 1), (857, true, 1), (910, true, 1), (957, true, 1), (2379, true, 7), (2381, true, 7), (2382, false, 19), (2383, true, 6), (2384, false, 11), (2385, true, 7), (2386, true, 8), (2387, true, 3), (2388, true, 6)]
    [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1284, false, 1), (1285, false, 1), (1316, false, 1), (1318, false, 1), (1320, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf153 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 50), (36, true, 30), (46, true, 30), (66, true, 48), (69, true, 48), (91, true, 20), (122, true, 20), (152, true, 6), (168, true, 10), (169, true, 10), (195, true, 54), (203, true, 54), (207, true, 20), (208, true, 18), (211, true, 96), (213, true, 54), (214, true, 33), (215, true, 35), (216, true, 47), (217, true, 29), (242, true, 6), (245, true, 20), (252, true, 20), (259, true, 20), (299, true, 6), (302, true, 20), (309, true, 20), (316, true, 20), (345, true, 6), (359, true, 6), (370, true, 12), (371, true, 24), (375, true, 20), (386, true, 50), (397, true, 44), (414, true, 24), (424, true, 24), (425, true, 6), (438, true, 12), (478, true, 3), (662, true, 50), (663, true, 50), (664, true, 44), (665, true, 50), (666, true, 50), (667, true, 30), (696, true, 20), (2379, true, 30), (2381, true, 30), (2382, false, 24), (2383, true, 30), (2384, true, 30), (2385, false, 356)]
    [(102, false, 24), (108, false, 24), (116, false, 24)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
