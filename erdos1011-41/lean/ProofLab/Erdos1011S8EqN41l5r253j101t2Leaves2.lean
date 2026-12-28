import ProofLab.Erdos1011S8EqN41l5r253j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T2 잎 2개 (파트 2). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (21, true, 2), (36, true, 4), (46, true, 4), (47, true, 2), (66, true, 4), (69, true, 4), (88, true, 2), (92, true, 2), (97, true, 2), (117, true, 2), (122, true, 2), (128, true, 2), (153, true, 2), (163, true, 4), (169, true, 4), (180, true, 4), (189, true, 2), (195, true, 4), (200, true, 2), (203, true, 4), (210, true, 2), (211, true, 4), (213, true, 4), (217, true, 6), (221, true, 4), (226, true, 2), (231, true, 2), (239, true, 4), (251, true, 4), (258, true, 4), (263, true, 4), (270, true, 6), (277, true, 6), (283, true, 2), (286, true, 2), (296, true, 4), (307, true, 4), (313, true, 4), (320, true, 4), (324, true, 6), (334, true, 6), (343, true, 4), (349, true, 4), (360, true, 2), (365, true, 6), (373, true, 2), (383, true, 6), (393, true, 6), (404, true, 6), (411, true, 8), (426, true, 8), (436, true, 1), (662, true, 6), (663, true, 6), (664, true, 8), (665, true, 6), (666, true, 8), (667, true, 2), (669, true, 2), (697, true, 2), (801, true, 2), (2349, false, 32), (2350, false, 20), (2351, false, 40), (2352, true, 2), (2353, false, 52)]
    [(108, false, 2), (116, false, 2), (228, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 1), (5, true, 1), (21, true, 2), (31, true, 3), (36, true, 4), (46, true, 3), (50, true, 1), (56, true, 1), (66, true, 2), (69, true, 2), (88, true, 2), (96, true, 1), (117, true, 1), (119, true, 1), (128, true, 1), (151, true, 2), (163, true, 2), (180, true, 1), (195, true, 2), (200, true, 2), (206, true, 1), (211, true, 2), (215, true, 2), (226, true, 2), (229, true, 1), (239, true, 2), (244, true, 1), (250, true, 3), (258, true, 1), (266, true, 1), (283, true, 2), (286, true, 1), (296, true, 2), (303, true, 1), (307, true, 3), (313, true, 1), (323, true, 1), (343, true, 2), (349, true, 1), (365, true, 4), (373, true, 1), (384, true, 3), (393, true, 1), (411, true, 1), (478, true, 1), (662, true, 2), (664, true, 3), (665, true, 3), (666, true, 4), (667, true, 1), (778, true, 1), (801, true, 2), (2349, false, 23), (2350, false, 13), (2351, false, 9), (2352, true, 2), (2353, true, 2), (2354, false, 9)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
