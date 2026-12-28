import ProofLab.Erdos1011S8EqN41l5r253j101t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T3 잎 2개 (파트 18). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 84), (21, true, 46), (25, true, 28), (36, true, 88), (39, true, 70), (46, true, 88), (47, true, 88), (66, true, 42), (69, true, 42), (88, true, 46), (92, true, 42), (119, true, 46), (123, true, 42), (153, true, 42), (163, true, 46), (171, true, 42), (195, true, 42), (201, true, 28), (205, true, 42), (210, true, 42), (217, true, 60), (227, true, 28), (229, true, 18), (241, true, 28), (244, true, 60), (251, true, 88), (258, true, 60), (267, true, 12), (270, true, 6), (284, true, 28), (286, true, 18), (298, true, 28), (301, true, 60), (308, true, 88), (315, true, 60), (327, true, 18), (345, true, 14), (346, true, 14), (348, true, 12), (349, true, 6), (368, true, 70), (374, true, 60), (384, true, 88), (395, true, 60), (411, true, 18), (478, true, 21), (662, true, 84), (663, true, 84), (664, true, 130), (665, true, 88), (666, true, 130), (667, true, 42), (696, true, 42), (800, true, 18), (801, true, 28), (2349, true, 60), (2350, true, 42), (2351, false, 210), (2352, false, 536), (2353, false, 444)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 3 31 4 ++ [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t3Rows [⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 58), (21, true, 19), (25, true, 19), (36, true, 39), (39, true, 1), (46, true, 45), (54, true, 33), (66, true, 42), (69, true, 42), (86, true, 3), (95, true, 6), (97, true, 28), (117, true, 3), (128, true, 22), (151, true, 36), (160, true, 9), (170, true, 6), (179, true, 14), (180, true, 14), (189, true, 6), (195, true, 42), (201, true, 3), (203, true, 12), (211, true, 48), (213, true, 12), (217, true, 48), (221, true, 22), (227, true, 3), (241, true, 9), (248, true, 3), (263, true, 22), (270, true, 22), (275, true, 22), (284, true, 3), (298, true, 9), (305, true, 3), (320, true, 22), (327, true, 22), (332, true, 22), (345, true, 9), (352, true, 6), (357, true, 6), (368, true, 45), (380, true, 15), (395, true, 12), (404, true, 4), (406, true, 18), (415, true, 34), (426, true, 34), (457, true, 6), (478, true, 12), (662, true, 58), (663, true, 22), (664, true, 61), (665, true, 61), (666, true, 61), (667, true, 36), (669, true, 22), (801, true, 3), (2349, true, 36), (2351, false, 100), (2352, false, 27), (2353, true, 36), (2354, false, 239)]
    [(108, false, 6), (116, false, 6), (228, false, 6)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
