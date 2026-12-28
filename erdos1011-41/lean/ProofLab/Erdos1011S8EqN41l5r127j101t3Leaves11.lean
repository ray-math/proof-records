import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 11). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (21, true, 4), (25, true, 10), (34, true, 6), (35, true, 2), (36, true, 14), (46, true, 10), (47, true, 10), (66, true, 20), (69, true, 20), (97, true, 4), (128, true, 4), (180, true, 4), (195, true, 20), (203, true, 20), (208, true, 10), (210, true, 40), (213, true, 20), (214, true, 10), (216, true, 44), (268, true, 4), (325, true, 4), (371, true, 10), (380, true, 10), (394, true, 10), (412, true, 14), (428, true, 8), (429, true, 2), (438, true, 5), (662, true, 14), (663, true, 14), (664, true, 10), (665, true, 10), (666, true, 14), (667, true, 10), (776, true, 4), (2380, true, 14), (2381, false, 124)]
    [(102, false, 10), (108, false, 10), (116, false, 10)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (36, true, 4), (46, true, 4), (47, true, 2), (66, true, 4), (69, true, 4), (88, true, 2), (96, true, 4), (117, true, 2), (127, true, 4), (154, true, 2), (163, true, 4), (170, true, 2), (178, true, 6), (189, true, 2), (195, true, 4), (203, true, 4), (209, true, 4), (211, true, 2), (213, true, 4), (215, true, 6), (241, true, 3), (248, true, 4), (258, true, 2), (266, true, 4), (275, true, 3), (298, true, 3), (305, true, 4), (313, true, 2), (323, true, 4), (332, true, 3), (346, true, 2), (348, true, 2), (357, true, 2), (368, true, 5), (373, true, 2), (384, true, 6), (395, true, 4), (406, true, 2), (409, true, 6), (423, true, 5), (436, true, 1), (662, true, 6), (663, true, 6), (664, true, 6), (665, true, 6), (666, true, 6), (667, true, 2), (803, true, 2), (819, true, 1), (821, true, 2), (824, true, 2), (825, true, 1), (830, true, 1), (832, true, 2), (835, true, 2), (836, true, 1), (841, true, 1), (843, true, 2), (846, true, 2), (847, true, 1), (850, true, 1), (851, true, 2), (874, true, 1), (958, true, 1), (982, true, 1), (2379, false, 8), (2380, true, 2), (2381, true, 2), (2382, false, 24), (2383, false, 22), (2384, false, 36)]
    [(102, false, 2), (108, false, 2), (116, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1316, false, 2), (1348, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
