import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 68). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf136 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 32), (36, true, 30), (46, true, 30), (47, true, 26), (66, true, 8), (69, true, 8), (88, true, 2), (97, true, 4), (119, true, 2), (127, true, 4), (154, true, 28), (163, true, 6), (178, true, 4), (189, true, 4), (195, true, 32), (200, true, 2), (203, true, 32), (206, true, 4), (208, true, 7), (209, true, 33), (210, true, 5), (211, true, 5), (213, true, 32), (215, true, 36), (226, true, 2), (229, true, 4), (239, true, 30), (244, true, 4), (250, true, 10), (258, true, 4), (266, true, 4), (275, true, 4), (283, true, 2), (288, true, 4), (296, true, 30), (303, true, 4), (307, true, 10), (317, true, 4), (323, true, 4), (335, true, 4), (343, true, 30), (348, true, 8), (357, true, 16), (360, true, 12), (365, true, 58), (373, true, 8), (384, true, 38), (395, true, 12), (406, true, 4), (410, true, 12), (423, true, 8), (428, true, 24), (457, true, 4), (478, true, 10), (662, true, 32), (663, true, 32), (664, true, 34), (665, true, 34), (666, true, 6), (667, true, 28), (670, true, 4), (801, true, 2), (2379, true, 28), (2381, false, 150), (2382, false, 76), (2383, false, 32), (2384, true, 28)]
    [(102, false, 4), (108, false, 4), (116, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf137 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (36, true, 6), (46, true, 6), (47, true, 6), (56, true, 12), (97, true, 4), (128, true, 4), (153, true, 8), (154, true, 10), (179, true, 2), (180, true, 2), (195, true, 18), (203, true, 18), (208, true, 12), (209, true, 22), (210, true, 4), (211, true, 4), (213, true, 18), (217, true, 18), (221, true, 4), (239, true, 18), (263, true, 4), (270, true, 4), (277, true, 4), (296, true, 18), (320, true, 4), (327, true, 4), (334, true, 4), (343, true, 18), (357, true, 6), (359, true, 6), (360, true, 6), (365, true, 36), (384, true, 18), (404, true, 4), (415, true, 4), (426, true, 22), (478, true, 9), (662, true, 10), (663, true, 10), (664, true, 10), (665, true, 2), (667, true, 6), (669, true, 4), (2379, true, 6), (2381, false, 84), (2382, false, 18), (2383, true, 6), (2384, false, 88)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
