import ProofLab.Erdos1011S8EqN41l5r127j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R127J101T3 잎 2개 (파트 0). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (5, true, 10), (14, true, 4), (21, true, 10), (31, true, 2), (36, true, 16), (46, true, 14), (47, true, 2), (66, true, 4), (69, true, 4), (86, true, 12), (117, true, 12), (153, true, 2), (160, true, 14), (170, true, 2), (178, true, 2), (189, true, 2), (195, true, 4), (200, true, 12), (203, true, 4), (211, true, 6), (213, true, 4), (215, true, 6), (218, true, 2), (220, true, 2), (226, true, 12), (239, true, 14), (250, true, 14), (258, true, 2), (266, true, 2), (275, true, 2), (283, true, 12), (296, true, 14), (305, true, 14), (317, true, 2), (323, true, 2), (333, true, 2), (343, true, 14), (348, true, 2), (359, true, 2), (365, true, 16), (373, true, 2), (384, true, 16), (395, true, 4), (403, true, 2), (409, true, 4), (425, true, 4), (436, true, 1), (662, true, 2), (663, true, 2), (664, true, 14), (665, true, 12), (666, true, 14), (667, true, 2), (801, true, 12), (2379, false, 54), (2380, false, 120), (2381, false, 38), (2382, false, 20)]
    [(102, false, 2), (108, false, 2), (116, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r127j101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (7 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 127 101 3 34 7 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r127j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r127j101t3Rows [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(36, true, 6), (46, true, 6), (47, true, 6), (56, true, 12), (97, true, 4), (128, true, 4), (149, true, 10), (151, true, 8), (179, true, 2), (180, true, 2), (195, true, 18), (203, true, 18), (208, true, 12), (209, true, 22), (210, true, 4), (211, true, 4), (213, true, 18), (217, true, 18), (221, true, 4), (239, true, 18), (263, true, 4), (270, true, 4), (277, true, 4), (296, true, 18), (320, true, 4), (327, true, 4), (334, true, 4), (343, true, 18), (357, true, 6), (359, true, 6), (360, true, 6), (365, true, 36), (380, true, 18), (404, true, 4), (415, true, 4), (426, true, 22), (478, true, 9), (662, true, 10), (663, true, 2), (664, true, 10), (665, true, 10), (666, true, 10), (667, true, 6), (669, true, 4), (2379, false, 12), (2380, false, 84), (2382, true, 6), (2383, false, 88)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
