import ProofLab.Erdos1011S8EqN41l5r127j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T2 잎 2개 (파트 29). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 8), (21, true, 5), (36, true, 4), (39, true, 1), (47, true, 4), (53, true, 2), (91, true, 5), (97, true, 3), (119, true, 2), (123, true, 5), (128, true, 1), (141, true, 2), (150, true, 2), (157, true, 2), (160, true, 2), (168, true, 7), (179, true, 3), (195, true, 2), (201, true, 2), (203, true, 2), (205, true, 5), (211, true, 2), (213, true, 2), (217, true, 2), (220, true, 1), (234, true, 2), (242, true, 4), (246, true, 5), (248, true, 5), (260, true, 5), (264, true, 3), (271, true, 3), (278, true, 3), (284, true, 2), (298, true, 4), (301, true, 5), (305, true, 7), (315, true, 5), (320, true, 1), (324, true, 1), (332, true, 1), (338, true, 2), (345, true, 4), (352, true, 2), (357, true, 4), (368, true, 6), (377, true, 7), (385, true, 9), (399, true, 7), (406, true, 3), (417, true, 3), (423, true, 5), (478, true, 1), (662, true, 8), (663, true, 8), (664, true, 8), (665, true, 10), (666, true, 8), (667, true, 2), (669, true, 1), (696, true, 5), (783, true, 2), (2379, false, 17), (2380, true, 2), (2381, true, 8), (2382, true, 7), (2383, true, 2), (2384, false, 24), (2385, false, 30), (2386, false, 51), (2387, false, 18)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t2_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 2 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t2Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 5), (21, true, 6), (36, true, 3), (47, true, 3), (86, true, 1), (98, true, 3), (117, true, 1), (128, true, 3), (151, true, 2), (160, true, 1), (180, true, 3), (195, true, 2), (201, true, 1), (203, true, 2), (205, true, 2), (211, true, 2), (213, true, 2), (217, true, 2), (220, true, 1), (227, true, 1), (231, true, 2), (242, true, 3), (246, true, 2), (253, true, 3), (260, true, 2), (264, true, 1), (271, true, 3), (278, true, 1), (284, true, 1), (286, true, 2), (298, true, 3), (301, true, 2), (308, true, 3), (315, true, 2), (321, true, 1), (324, true, 3), (332, true, 1), (345, true, 3), (352, true, 2), (359, true, 2), (370, true, 5), (374, true, 2), (380, true, 5), (393, true, 2), (406, true, 1), (411, true, 3), (423, true, 3), (478, true, 1), (662, true, 5), (663, true, 3), (664, true, 6), (665, true, 6), (666, true, 6), (667, true, 2), (669, true, 1), (670, true, 2), (801, true, 1), (2379, false, 8), (2380, true, 2), (2381, true, 2), (2382, true, 2), (2383, true, 2), (2384, false, 7), (2385, false, 10), (2386, false, 29), (2387, true, 2), (2388, false, 14)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
