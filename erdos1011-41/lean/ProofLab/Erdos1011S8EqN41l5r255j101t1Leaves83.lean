import ProofLab.Erdos1011S8EqN41l5r255j101t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R255J101T1 잎 2개 (파트 83). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf166 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (5, true, 2), (36, true, 3), (47, true, 3), (51, true, 3), (66, true, 2), (69, true, 2), (91, true, 2), (98, true, 1), (123, true, 3), (142, true, 1), (154, true, 2), (164, true, 1), (171, true, 3), (181, true, 1), (188, true, 1), (195, true, 2), (203, true, 2), (206, true, 2), (211, true, 4), (213, true, 2), (217, true, 3), (231, true, 1), (239, true, 1), (245, true, 2), (252, true, 2), (259, true, 3), (269, true, 1), (296, true, 1), (302, true, 2), (308, true, 2), (316, true, 3), (343, true, 1), (349, true, 1), (359, true, 1), (365, true, 3), (375, true, 2), (383, true, 4), (396, true, 4), (413, true, 2), (424, true, 2), (457, true, 1), (662, true, 5), (663, true, 4), (664, true, 4), (665, true, 5), (666, true, 2), (667, true, 2), (696, true, 2), (757, true, 1), (2151, true, 3), (2152, false, 12), (2153, true, 3), (2154, false, 17), (2155, false, 6), (2156, true, 2), (2157, true, 3), (2158, false, 21)]
    [(102, false, 1), (108, false, 1), (116, false, 1), (228, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf167 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 5), (21, true, 2), (36, true, 2), (47, true, 2), (53, true, 3), (66, true, 2), (69, true, 2), (98, true, 2), (102, true, 1), (123, true, 1), (128, true, 2), (141, true, 1), (151, true, 2), (164, true, 1), (171, true, 1), (174, true, 1), (181, true, 3), (188, true, 2), (195, true, 2), (203, true, 2), (210, true, 2), (211, true, 1), (213, true, 2), (217, true, 3), (221, true, 3), (239, true, 1), (262, true, 2), (269, true, 2), (276, true, 3), (288, true, 1), (296, true, 1), (315, true, 1), (320, true, 3), (327, true, 3), (334, true, 3), (343, true, 1), (348, true, 1), (360, true, 1), (365, true, 3), (385, true, 2), (396, true, 2), (404, true, 3), (413, true, 4), (426, true, 5), (457, true, 1), (662, true, 4), (663, true, 3), (664, true, 4), (665, true, 5), (666, true, 4), (667, true, 2), (669, true, 2), (715, true, 1), (2151, true, 2), (2152, false, 4), (2153, true, 3), (2154, false, 8), (2155, false, 21), (2156, true, 1), (2157, true, 2), (2158, true, 2), (2159, false, 26)]
    [(102, false, 1), (108, false, 1), (116, false, 1), (228, false, 1)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
