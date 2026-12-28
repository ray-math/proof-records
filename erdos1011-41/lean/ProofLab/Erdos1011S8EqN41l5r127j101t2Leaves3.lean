import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 3). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 8), (5, true, 5), (21, true, 6), (36, true, 3), (48, true, 2), (53, true, 2), (66, true, 2), (69, true, 2), (86, true, 1), (91, true, 1), (97, true, 5), (117, true, 1), (123, true, 1), (128, true, 2), (129, true, 3), (154, true, 2), (160, true, 2), (168, true, 1), (179, true, 5), (188, true, 1), (195, true, 3), (200, true, 1), (203, true, 3), (211, true, 4), (213, true, 3), (217, true, 4), (221, true, 6), (226, true, 1), (229, true, 1), (239, true, 3), (248, true, 2), (256, true, 1), (263, true, 6), (267, true, 6), (277, true, 7), (283, true, 1), (288, true, 1), (296, true, 3), (307, true, 2), (317, true, 1), (320, true, 6), (327, true, 6), (334, true, 7), (343, true, 3), (348, true, 2), (357, true, 2), (365, true, 5), (374, true, 1), (380, true, 4), (392, true, 3), (404, true, 7), (410, true, 8), (426, true, 9), (457, true, 1), (662, true, 8), (663, true, 8), (664, true, 9), (665, true, 9), (666, true, 7), (667, true, 2), (669, true, 5), (697, true, 1), (801, true, 1), (2379, false, 8), (2380, false, 22), (2381, true, 1), (2382, true, 2), (2383, false, 63), (2384, false, 31)]
    [(102, false, 1), (108, false, 1), (116, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 15), (5, true, 8), (21, true, 19), (36, true, 16), (47, true, 10), (53, true, 10), (54, true, 6), (66, true, 2), (69, true, 2), (86, true, 6), (98, true, 5), (117, true, 6), (128, true, 5), (154, true, 10), (160, true, 7), (180, true, 5), (188, true, 1), (195, true, 11), (200, true, 6), (203, true, 11), (210, true, 2), (211, true, 10), (213, true, 11), (217, true, 12), (221, true, 5), (226, true, 6), (239, true, 16), (248, true, 7), (263, true, 5), (270, true, 5), (277, true, 6), (283, true, 6), (296, true, 16), (307, true, 7), (320, true, 5), (327, true, 5), (334, true, 6), (343, true, 16), (353, true, 1), (357, true, 10), (365, true, 26), (378, true, 1), (380, true, 17), (400, true, 2), (404, true, 6), (415, true, 7), (426, true, 16), (457, true, 1), (478, true, 4), (662, true, 15), (663, true, 15), (664, true, 21), (665, true, 21), (666, true, 11), (667, true, 10), (669, true, 5), (801, true, 6), (2379, false, 33), (2380, false, 97), (2381, true, 8), (2382, true, 10), (2383, false, 95), (2384, true, 10)]
    [(102, false, 1), (108, false, 1), (116, false, 1)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
