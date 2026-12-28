import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 67). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf134 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 8), (5, true, 9), (21, true, 5), (25, true, 8), (34, true, 6), (35, true, 4), (36, true, 13), (46, true, 8), (47, true, 4), (66, true, 8), (69, true, 8), (97, true, 1), (128, true, 1), (180, true, 1), (195, true, 12), (203, true, 12), (208, true, 4), (210, true, 20), (213, true, 12), (216, true, 17), (218, true, 4), (220, true, 4), (267, true, 1), (324, true, 1), (370, true, 3), (371, true, 5), (385, true, 4), (411, true, 1), (425, true, 4), (459, true, 4), (662, true, 9), (663, true, 9), (664, true, 8), (665, true, 8), (666, true, 9), (667, true, 8), (776, true, 1), (2379, true, 8), (2380, false, 64)]
    [(102, false, 4), (108, false, 4), (116, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf135 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (21, true, 4), (31, true, 6), (36, true, 6), (46, true, 6), (88, true, 2), (91, true, 2), (119, true, 2), (122, true, 2), (154, true, 2), (163, true, 2), (170, true, 2), (195, true, 2), (200, true, 4), (203, true, 2), (211, true, 2), (213, true, 2), (215, true, 2), (226, true, 4), (239, true, 6), (244, true, 2), (250, true, 4), (258, true, 2), (283, true, 4), (296, true, 6), (303, true, 2), (307, true, 4), (313, true, 2), (343, true, 6), (357, true, 2), (365, true, 8), (373, true, 2), (384, true, 6), (393, true, 2), (428, true, 2), (478, true, 1), (662, true, 2), (663, true, 2), (664, true, 6), (665, true, 6), (666, true, 4), (667, true, 2), (774, true, 2), (801, true, 2), (2379, true, 4), (2380, true, 4), (2381, false, 44), (2382, false, 22), (2383, false, 6), (2384, false, 10)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
