import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 9). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 26), (6, true, 6), (21, true, 6), (36, true, 22), (39, true, 6), (47, true, 18), (66, true, 22), (69, true, 22), (98, true, 4), (102, true, 2), (123, true, 2), (129, true, 4), (152, true, 22), (171, true, 2), (174, true, 2), (181, true, 6), (188, true, 2), (195, true, 22), (205, true, 4), (211, true, 22), (216, true, 10), (217, true, 12), (220, true, 6), (226, true, 2), (234, true, 2), (239, true, 2), (246, true, 2), (248, true, 4), (262, true, 6), (271, true, 4), (275, true, 8), (303, true, 4), (305, true, 4), (317, true, 2), (321, true, 6), (328, true, 4), (332, true, 6), (338, true, 2), (343, true, 2), (357, true, 2), (365, true, 16), (368, true, 8), (378, true, 4), (380, true, 4), (399, true, 2), (406, true, 8), (417, true, 4), (418, true, 2), (423, true, 8), (478, true, 11), (662, true, 30), (663, true, 32), (664, true, 8), (665, true, 32), (666, true, 30), (667, true, 22), (669, true, 4), (803, true, 2), (811, true, 2), (814, true, 2), (815, true, 2), (823, true, 2), (826, true, 2), (827, true, 2), (830, true, 2), (857, true, 2), (875, true, 2), (2350, true, 4), (2352, true, 24), (2353, true, 14), (2354, false, 24), (2355, true, 22), (2356, true, 22)]
    [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1190, false, 2), (1254, false, 2), (1262, false, 2), (1270, false, 2), (1286, false, 2), (1318, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 12), (5, true, 1), (14, true, 1), (21, true, 4), (36, true, 10), (47, true, 7), (66, true, 6), (69, true, 6), (91, true, 6), (98, true, 4), (119, true, 1), (123, true, 6), (128, true, 3), (142, true, 1), (152, true, 6), (157, true, 1), (160, true, 1), (171, true, 7), (180, true, 2), (181, true, 2), (195, true, 6), (200, true, 1), (205, true, 9), (211, true, 6), (216, true, 6), (231, true, 3), (235, true, 1), (239, true, 1), (246, true, 9), (250, true, 9), (260, true, 9), (264, true, 1), (271, true, 4), (278, true, 1), (283, true, 1), (288, true, 3), (296, true, 1), (301, true, 9), (307, true, 10), (315, true, 9), (328, true, 3), (338, true, 1), (343, true, 1), (352, true, 4), (359, true, 1), (365, true, 7), (374, true, 10), (383, true, 10), (396, true, 10), (406, true, 1), (417, true, 4), (428, true, 1), (478, true, 3), (662, true, 16), (663, true, 15), (664, true, 6), (665, true, 13), (666, true, 15), (667, true, 6), (696, true, 6), (778, true, 3), (783, true, 1), (2349, false, 37), (2350, true, 6), (2351, false, 5), (2352, true, 6), (2353, true, 15), (2354, true, 9), (2355, false, 54), (2356, false, 34)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
