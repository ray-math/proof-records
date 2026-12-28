import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 71). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf142 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (36, true, 3), (47, true, 3), (53, true, 3), (56, true, 3), (97, true, 1), (128, true, 1), (153, true, 2), (154, true, 4), (180, true, 1), (195, true, 6), (203, true, 6), (208, true, 3), (209, true, 7), (210, true, 1), (211, true, 1), (213, true, 6), (217, true, 6), (221, true, 1), (239, true, 6), (263, true, 1), (267, true, 1), (277, true, 1), (296, true, 6), (320, true, 1), (324, true, 1), (334, true, 1), (343, true, 6), (357, true, 3), (360, true, 3), (365, true, 12), (383, true, 6), (404, true, 1), (410, true, 1), (426, true, 7), (478, true, 3), (662, true, 4), (663, true, 4), (664, true, 4), (665, true, 2), (667, true, 3), (669, true, 1), (2379, true, 3), (2381, false, 33), (2382, true, 3), (2383, true, 3), (2384, false, 25)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf143 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 15), (21, true, 10), (36, true, 7), (47, true, 7), (91, true, 6), (97, true, 4), (119, true, 1), (123, true, 6), (128, true, 3), (141, true, 1), (150, true, 6), (157, true, 1), (164, true, 1), (168, true, 7), (179, true, 4), (195, true, 6), (201, true, 1), (203, true, 6), (206, true, 6), (210, true, 2), (211, true, 4), (213, true, 6), (215, true, 6), (220, true, 3), (234, true, 1), (239, true, 7), (246, true, 6), (250, true, 6), (256, true, 6), (262, true, 4), (267, true, 4), (275, true, 4), (283, true, 1), (296, true, 7), (301, true, 6), (307, true, 7), (315, true, 6), (321, true, 3), (324, true, 3), (332, true, 3), (339, true, 1), (343, true, 7), (348, true, 1), (357, true, 7), (365, true, 13), (374, true, 7), (385, true, 13), (392, true, 7), (402, true, 2), (407, true, 2), (410, true, 4), (423, true, 10), (478, true, 3), (662, true, 10), (663, true, 15), (664, true, 15), (665, true, 16), (666, true, 15), (667, true, 6), (669, true, 3), (696, true, 6), (783, true, 1), (2379, true, 6), (2380, true, 8), (2381, false, 48), (2382, true, 6), (2383, true, 6), (2384, true, 6), (2385, false, 23), (2386, false, 42), (2387, false, 38)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
