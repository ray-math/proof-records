import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 85). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf170 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 34), (21, true, 12), (30, true, 12), (36, true, 28), (53, true, 18), (91, true, 6), (98, true, 12), (102, true, 6), (122, true, 6), (128, true, 2), (129, true, 10), (133, true, 6), (153, true, 22), (168, true, 4), (169, true, 2), (181, true, 12), (188, true, 6), (195, true, 22), (203, true, 22), (209, true, 16), (211, true, 6), (213, true, 22), (215, true, 22), (242, true, 22), (260, true, 6), (269, true, 6), (276, true, 6), (299, true, 22), (313, true, 6), (324, true, 6), (333, true, 6), (345, true, 22), (359, true, 22), (370, true, 44), (388, true, 22), (399, true, 6), (413, true, 6), (424, true, 28), (478, true, 11), (662, true, 46), (663, true, 46), (664, true, 34), (665, true, 12), (666, true, 46), (667, true, 22), (803, true, 6), (822, true, 6), (824, true, 6), (825, true, 6), (833, true, 6), (835, true, 6), (836, true, 6), (844, true, 6), (846, true, 6), (847, true, 6), (850, true, 6), (877, true, 6), (904, true, 6), (932, true, 6), (2379, true, 34), (2380, true, 34), (2381, true, 34), (2382, false, 90), (2383, true, 28), (2384, true, 22), (2385, true, 18), (2386, false, 140)]
    [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1268, false, 6), (1270, false, 6), (1284, false, 6), (1285, false, 6), (1316, false, 6), (1317, false, 6), (1348, false, 6), (1349, false, 6)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf171 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 124), (36, true, 72), (66, true, 114), (69, true, 114), (91, true, 40), (98, true, 12), (102, true, 24), (122, true, 40), (129, true, 12), (133, true, 24), (150, true, 3), (168, true, 20), (169, true, 20), (181, true, 12), (188, true, 24), (195, true, 117), (203, true, 117), (207, true, 40), (208, true, 42), (211, true, 216), (213, true, 117), (214, true, 66), (215, true, 76), (216, true, 103), (217, true, 61), (238, true, 3), (245, true, 28), (252, true, 40), (259, true, 40), (269, true, 12), (276, true, 12), (299, true, 3), (302, true, 28), (309, true, 40), (316, true, 40), (326, true, 12), (333, true, 12), (346, true, 3), (360, true, 3), (371, true, 63), (375, true, 28), (386, true, 100), (397, true, 97), (413, true, 69), (424, true, 72), (438, true, 27), (458, true, 3), (662, true, 106), (663, true, 112), (664, true, 100), (665, true, 100), (666, true, 136), (667, true, 60), (696, true, 28), (803, true, 12), (810, true, 12), (821, true, 12), (822, true, 12), (824, true, 12), (825, true, 12), (832, true, 12), (833, true, 12), (835, true, 12), (836, true, 12), (843, true, 12), (844, true, 12), (846, true, 12), (847, true, 12), (877, true, 12), (900, true, 12), (901, true, 12), (957, true, 12), (2379, true, 60), (2380, true, 84), (2381, true, 84), (2382, false, 177), (2383, true, 72), (2384, true, 84), (2386, true, 72), (2387, false, 712)]
    [(102, false, 57), (108, false, 57), (116, false, 57), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 12), (1260, false, 12), (1268, false, 12), (1272, false, 12), (1284, false, 12), (1316, false, 12), (1348, false, 12)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
