import ProofLab.Erdos1011S8EqN41l7r247j149t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R247J149T3 잎 2개 (파트 2). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t3Rows [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(56, true, 10), (66, true, 10), (90, true, 10), (95, true, 15), (96, true, 5), (97, true, 15), (98, true, 5), (105, true, 10), (109, true, 10), (155, true, 2), (156, true, 2), (157, true, 2), (158, true, 2), (159, true, 2), (160, true, 2), (161, true, 2), (288, true, 5), (1489, false, 20)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t3Rows [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (26, true, 1), (30, true, 1), (36, true, 7), (43, true, 2), (46, true, 4), (52, true, 3), (55, true, 6), (66, true, 2), (90, true, 2), (93, true, 2), (97, true, 2), (105, true, 2), (107, true, 2), (134, true, 2), (136, true, 2), (156, true, 2), (167, true, 4), (171, true, 2), (173, true, 4), (182, true, 4), (186, true, 2), (193, true, 6), (200, true, 2), (288, true, 1), (472, true, 7), (473, true, 4), (475, true, 4), (476, true, 5), (477, true, 2), (481, true, 2), (492, true, 1), (497, true, 3), (1487, true, 5), (1488, true, 7), (1489, true, 2), (1490, false, 4), (1492, false, 24)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
