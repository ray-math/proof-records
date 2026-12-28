import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 90). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf180 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 70), (21, true, 62), (36, true, 72), (91, true, 14), (97, true, 23), (122, true, 14), (129, true, 23), (153, true, 56), (169, true, 14), (182, true, 23), (195, true, 56), (200, true, 9), (203, true, 56), (209, true, 10), (210, true, 30), (211, true, 16), (213, true, 56), (215, true, 35), (217, true, 21), (235, true, 2), (239, true, 65), (246, true, 7), (250, true, 7), (256, true, 14), (264, true, 9), (267, true, 5), (271, true, 11), (278, true, 9), (292, true, 2), (296, true, 65), (303, true, 7), (307, true, 7), (313, true, 14), (319, true, 9), (326, true, 16), (333, true, 9), (343, true, 56), (359, true, 18), (360, true, 40), (365, true, 121), (378, true, 7), (383, true, 63), (393, true, 14), (403, true, 9), (414, true, 16), (425, true, 65), (478, true, 28), (662, true, 86), (663, true, 86), (664, true, 77), (665, true, 21), (666, true, 93), (667, true, 56), (777, true, 2), (803, true, 7), (808, true, 7), (819, true, 7), (820, true, 7), (821, true, 7), (822, true, 14), (823, true, 7), (824, true, 14), (825, true, 7), (830, true, 7), (831, true, 7), (832, true, 7), (833, true, 14), (834, true, 7), (835, true, 14), (836, true, 7), (841, true, 7), (842, true, 7), (843, true, 7), (844, true, 14), (845, true, 7), (846, true, 14), (847, true, 7), (850, true, 7), (877, true, 7), (928, true, 7), (932, true, 7), (958, true, 7), (2379, true, 70), (2380, true, 63), (2381, true, 63), (2382, true, 56), (2383, false, 114), (2384, true, 35), (2385, true, 63), (2386, false, 337)]
    [(1252, false, 7), (1253, false, 7), (1254, false, 7), (1256, false, 7), (1260, false, 7), (1268, false, 7), (1270, false, 7), (1284, false, 7), (1316, false, 7), (1348, false, 7)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf181 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (34, true, 2), (35, true, 2), (36, true, 5), (66, true, 4), (69, true, 4), (97, true, 1), (128, true, 1), (182, true, 1), (195, true, 6), (203, true, 6), (204, true, 1), (205, true, 1), (210, true, 8), (213, true, 6), (216, true, 9), (261, true, 2), (264, true, 2), (267, true, 1), (326, true, 1), (370, true, 1), (371, true, 3), (388, true, 2), (411, true, 1), (425, true, 2), (459, true, 2), (662, true, 5), (663, true, 5), (664, true, 4), (665, true, 4), (666, true, 5), (667, true, 4), (749, true, 1), (2379, true, 5), (2380, true, 5), (2381, true, 5), (2382, true, 6), (2385, true, 4), (2386, true, 6), (2387, false, 23)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
