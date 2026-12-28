import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 84). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf168 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 60), (5, true, 40), (21, true, 50), (36, true, 32), (53, true, 8), (91, true, 14), (98, true, 22), (102, true, 18), (122, true, 14), (128, true, 14), (129, true, 8), (133, true, 18), (152, true, 28), (168, true, 14), (181, true, 22), (188, true, 18), (195, true, 28), (203, true, 28), (210, true, 10), (211, true, 18), (213, true, 28), (217, true, 28), (239, true, 37), (250, true, 9), (269, true, 4), (276, true, 18), (296, true, 37), (307, true, 9), (328, true, 4), (333, true, 2), (335, true, 16), (343, true, 28), (359, true, 20), (360, true, 8), (365, true, 65), (383, true, 37), (413, true, 4), (424, true, 46), (478, true, 14), (662, true, 64), (663, true, 64), (664, true, 32), (665, true, 60), (666, true, 82), (667, true, 28), (803, true, 18), (819, true, 9), (821, true, 9), (824, true, 4), (825, true, 18), (830, true, 9), (832, true, 9), (835, true, 4), (836, true, 18), (841, true, 9), (843, true, 9), (846, true, 4), (847, true, 18), (850, true, 18), (877, true, 5), (901, true, 9), (904, true, 9), (928, true, 9), (959, true, 4), (2379, true, 46), (2380, true, 46), (2381, true, 46), (2382, false, 132), (2383, true, 32), (2384, false, 234), (2385, true, 60)]
    [(1252, false, 18), (1253, false, 18), (1254, false, 18), (1256, false, 18), (1260, false, 18), (1262, false, 18), (1268, false, 18), (1270, false, 18), (1284, false, 18), (1286, false, 14), (1316, false, 18), (1318, false, 14), (1348, false, 18), (1350, false, 14)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf169 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (34, true, 2), (35, true, 2), (36, true, 4), (66, true, 4), (69, true, 4), (98, true, 2), (129, true, 2), (181, true, 2), (195, true, 4), (203, true, 4), (208, true, 1), (210, true, 7), (213, true, 4), (214, true, 2), (216, true, 10), (269, true, 2), (325, true, 2), (370, true, 2), (389, true, 2), (394, true, 2), (412, true, 4), (424, true, 2), (438, true, 1), (662, true, 4), (663, true, 4), (664, true, 2), (665, true, 2), (666, true, 4), (667, true, 2), (749, true, 1), (776, true, 1), (2379, true, 3), (2380, true, 3), (2381, true, 3), (2382, false, 6), (2383, true, 2), (2384, true, 4), (2385, false, 28)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
