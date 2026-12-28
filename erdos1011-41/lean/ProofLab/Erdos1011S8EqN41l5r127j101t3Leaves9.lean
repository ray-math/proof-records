import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 9). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 22), (3, true, 2), (21, true, 12), (36, true, 18), (97, true, 4), (133, true, 4), (150, true, 18), (175, true, 4), (179, true, 4), (188, true, 4), (195, true, 18), (203, true, 18), (209, true, 10), (210, true, 4), (211, true, 4), (213, true, 18), (215, true, 18), (220, true, 4), (239, true, 18), (262, true, 4), (267, true, 4), (278, true, 4), (296, true, 18), (333, true, 4), (343, true, 18), (357, true, 4), (359, true, 14), (365, true, 36), (380, true, 18), (402, true, 4), (410, true, 4), (423, true, 10), (424, true, 6), (425, true, 6), (478, true, 9), (662, true, 2), (663, true, 18), (664, true, 22), (665, true, 18), (666, true, 18), (667, true, 18), (672, true, 4), (2380, false, 72), (2381, true, 18), (2383, true, 22), (2386, true, 22), (2387, true, 22)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 16), (21, true, 10), (25, true, 2), (36, true, 6), (98, true, 4), (102, true, 6), (128, true, 4), (133, true, 6), (150, true, 6), (181, true, 4), (188, true, 6), (195, true, 6), (203, true, 6), (205, true, 6), (210, true, 2), (211, true, 4), (213, true, 6), (216, true, 6), (220, true, 4), (226, true, 6), (234, true, 6), (239, true, 12), (250, true, 6), (262, true, 4), (271, true, 4), (275, true, 10), (283, true, 6), (291, true, 6), (296, true, 12), (307, true, 6), (321, true, 4), (324, true, 2), (328, true, 2), (332, true, 10), (343, true, 10), (345, true, 2), (357, true, 12), (365, true, 18), (383, true, 12), (402, true, 4), (413, true, 4), (423, true, 16), (478, true, 3), (662, true, 4), (663, true, 10), (664, true, 10), (665, true, 10), (666, true, 16), (667, true, 6), (669, true, 4), (720, true, 6), (2380, false, 82), (2381, true, 12), (2382, true, 12), (2383, true, 12), (2384, true, 6), (2385, true, 6), (2386, false, 60), (2387, false, 26)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
