import ProofLab.Erdos1011S8EqN41l7r247j149t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R247J149T2 잎 2개 (파트 6). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 11), (21, true, 10), (23, true, 8), (36, true, 6), (43, true, 3), (46, true, 10), (52, true, 11), (55, true, 10), (66, true, 2), (90, true, 2), (97, true, 2), (105, true, 2), (109, true, 2), (134, true, 3), (136, true, 2), (148, true, 1), (156, true, 2), (167, true, 7), (171, true, 4), (173, true, 7), (180, true, 7), (193, true, 7), (200, true, 2), (205, true, 1), (218, true, 1), (227, true, 1), (288, true, 1), (472, true, 5), (473, true, 6), (475, true, 7), (476, true, 13), (477, true, 2), (492, true, 5), (541, true, 2), (554, true, 2), (555, true, 2), (557, true, 1), (562, true, 2), (571, true, 1), (573, true, 2), (577, true, 1), (603, true, 1), (1487, true, 5), (1488, true, 3), (1489, false, 23), (1490, false, 28)]
    [(1132, false, 2), (1133, false, 2), (1134, false, 2), (1164, false, 2), (1166, false, 2), (1196, false, 2), (1198, false, 1), (1260, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 8), (1, true, 4), (6, true, 2), (23, true, 4), (36, true, 6), (43, true, 6), (46, true, 4), (51, true, 6), (52, true, 10), (66, true, 6), (90, true, 6), (97, true, 6), (105, true, 6), (109, true, 6), (148, true, 2), (149, true, 2), (160, true, 6), (205, true, 4), (212, true, 4), (219, true, 4), (227, true, 4), (288, true, 3), (472, true, 6), (473, true, 10), (475, true, 4), (476, true, 6), (477, true, 6), (490, true, 4), (1487, true, 6), (1488, true, 6), (1489, false, 4), (1490, true, 6), (1491, false, 20)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
