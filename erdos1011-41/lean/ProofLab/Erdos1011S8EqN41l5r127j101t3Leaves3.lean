import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 3). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (5, true, 6), (21, true, 6), (31, true, 10), (36, true, 12), (66, true, 4), (69, true, 4), (86, true, 8), (117, true, 8), (154, true, 2), (160, true, 10), (169, true, 2), (180, true, 2), (188, true, 2), (195, true, 4), (200, true, 8), (203, true, 4), (211, true, 6), (213, true, 4), (215, true, 6), (218, true, 2), (220, true, 2), (226, true, 8), (239, true, 10), (248, true, 10), (260, true, 2), (266, true, 2), (276, true, 2), (283, true, 8), (296, true, 10), (307, true, 10), (313, true, 2), (324, true, 2), (335, true, 2), (343, true, 10), (349, true, 2), (357, true, 2), (365, true, 12), (374, true, 2), (380, true, 12), (393, true, 4), (402, true, 2), (409, true, 4), (424, true, 4), (436, true, 1), (662, true, 2), (663, true, 2), (664, true, 10), (665, true, 10), (666, true, 8), (667, true, 2), (801, true, 8), (2379, false, 46), (2380, false, 80), (2381, true, 2), (2382, false, 24), (2383, true, 2), (2384, false, 22)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 18), (36, true, 18), (47, true, 18), (66, true, 8), (69, true, 8), (154, true, 18), (160, true, 4), (188, true, 4), (195, true, 22), (203, true, 22), (208, true, 10), (209, true, 20), (210, true, 10), (211, true, 6), (213, true, 22), (214, true, 4), (215, true, 30), (239, true, 18), (248, true, 4), (276, true, 4), (296, true, 18), (307, true, 4), (335, true, 4), (343, true, 18), (353, true, 4), (357, true, 16), (360, true, 2), (365, true, 36), (377, true, 4), (380, true, 22), (400, true, 8), (406, true, 4), (409, true, 8), (423, true, 2), (424, true, 10), (428, true, 10), (457, true, 4), (478, true, 5), (662, true, 18), (663, true, 18), (664, true, 18), (665, true, 18), (667, true, 18), (2379, false, 12), (2380, false, 76), (2381, true, 18), (2382, false, 24), (2383, true, 18), (2384, true, 18)]
    [(102, false, 4), (108, false, 4), (116, false, 4)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
