import ProofLab.Erdos1011S8EqN41l5r253j101t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l5_R253J101T2 잎 2개 (파트 21). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (21, true, 1), (25, true, 1), (39, true, 2), (220, true, 2), (264, true, 2), (271, true, 1), (278, true, 2), (319, true, 2), (326, true, 1), (333, true, 2), (406, true, 2), (417, true, 1), (423, true, 2), (662, true, 2), (663, true, 2), (664, true, 2), (665, true, 2), (666, true, 2), (803, true, 1), (821, true, 1), (824, true, 1), (827, true, 1), (830, true, 1), (858, true, 1), (2353, true, 1), (2355, false, 8), (2357, false, 7), (2358, false, 5)]
    [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1190, false, 1), (1222, false, 1), (1254, false, 1), (1262, false, 1), (1270, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l5r253j101t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (4 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 5 5 39 13 253 101 2 31 4 ++ [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l5r253j101t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l5r253j101t2Rows [⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(46, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 6), (3, true, 6), (4, true, 4), (21, true, 2), (24, true, 2), (36, true, 8), (39, true, 2), (66, true, 6), (69, true, 6), (86, true, 2), (117, true, 2), (153, true, 6), (160, true, 2), (195, true, 6), (201, true, 2), (211, true, 6), (216, true, 2), (217, true, 4), (227, true, 2), (239, true, 2), (253, true, 2), (283, true, 2), (296, true, 2), (307, true, 2), (345, true, 2), (368, true, 2), (370, true, 6), (388, true, 2), (478, true, 3), (663, true, 2), (664, true, 8), (666, true, 8), (667, true, 6), (801, true, 2), (2349, false, 2), (2350, true, 6), (2351, true, 6), (2352, true, 8), (2354, true, 2), (2355, false, 8), (2356, true, 6), (2358, true, 8)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
