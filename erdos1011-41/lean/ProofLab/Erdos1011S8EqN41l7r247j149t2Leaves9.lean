import ProofLab.Erdos1011S8EqN41l7r247j149t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R247J149T2 잎 2개 (파트 9). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 1), (21, true, 1), (36, true, 2), (38, true, 1), (46, true, 1), (170, true, 2), (197, true, 1), (472, true, 1), (473, true, 1), (475, true, 2), (476, true, 2), (541, true, 1), (555, true, 1), (577, true, 1), (615, true, 1), (1487, true, 2), (1488, true, 1), (1490, false, 1), (1492, false, 3)]
    [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1165, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(21, true, 2), (30, true, 2), (36, true, 6), (38, true, 2), (52, true, 2), (55, true, 2), (66, true, 2), (90, true, 2), (96, true, 2), (105, true, 2), (109, true, 2), (134, true, 2), (136, true, 2), (156, true, 2), (171, true, 4), (186, true, 4), (193, true, 4), (200, true, 4), (288, true, 1), (472, true, 2), (473, true, 2), (475, true, 6), (476, true, 6), (477, true, 2), (534, true, 4), (1487, true, 6), (1488, true, 6), (1489, true, 2), (1492, true, 2), (1493, false, 16)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
