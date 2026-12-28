import ProofLab.Erdos1011S8EqN41l5r255j101t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R255J101T1 잎 2개 (파트 80). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf160 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 38), (5, true, 30), (21, true, 30), (36, true, 30), (46, true, 30), (92, true, 8), (122, true, 8), (151, true, 30), (170, true, 8), (220, true, 8), (231, true, 8), (258, true, 8), (263, true, 8), (271, true, 8), (275, true, 8), (286, true, 8), (313, true, 8), (320, true, 8), (327, true, 8), (332, true, 8), (349, true, 6), (352, true, 2), (365, true, 30), (395, true, 8), (404, true, 4), (406, true, 4), (417, true, 8), (423, true, 6), (426, true, 2), (478, true, 15), (662, true, 38), (663, true, 8), (664, true, 38), (665, true, 38), (666, true, 38), (667, true, 30), (697, true, 8), (2151, true, 30), (2152, false, 30), (2153, false, 32), (2154, true, 38), (2155, true, 30), (2156, true, 30), (2157, true, 38), (2158, true, 30), (2159, true, 30)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r255j101t1_leaf161 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 255 101 1 30 3 ++ [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r255j101t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r255j101t1Rows [⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (5, true, 7), (21, true, 6), (30, true, 6), (36, true, 10), (47, true, 10), (66, true, 6), (69, true, 6), (96, true, 10), (123, true, 4), (127, true, 6), (142, true, 4), (149, true, 6), (164, true, 3), (171, true, 4), (181, true, 10), (188, true, 3), (195, true, 6), (201, true, 4), (203, true, 6), (210, true, 3), (211, true, 6), (213, true, 6), (215, true, 9), (220, true, 6), (234, true, 4), (239, true, 7), (262, true, 10), (266, true, 10), (276, true, 10), (283, true, 4), (296, true, 7), (301, true, 4), (307, true, 4), (315, true, 4), (321, true, 6), (323, true, 6), (332, true, 6), (338, true, 4), (343, true, 7), (349, true, 2), (352, true, 2), (357, true, 7), (365, true, 13), (374, true, 4), (383, true, 10), (396, true, 7), (402, true, 10), (409, true, 13), (423, true, 16), (457, true, 3), (662, true, 16), (663, true, 12), (664, true, 12), (665, true, 16), (666, true, 12), (667, true, 6), (669, true, 6), (756, true, 4), (2151, true, 10), (2152, false, 53), (2153, true, 10), (2154, false, 34), (2155, false, 43), (2156, false, 60), (2157, false, 37)]
    [(102, false, 3), (108, false, 3), (116, false, 3), (228, false, 3)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
