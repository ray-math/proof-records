import ProofLab.Erdos1011S8EqN41l7r247j149t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R247J149T2 잎 2개 (파트 0). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 3), (21, true, 2), (33, true, 3), (36, true, 3), (46, true, 2), (114, true, 3), (204, true, 3), (212, true, 1), (217, true, 2), (228, true, 3), (472, true, 3), (473, true, 3), (475, true, 3), (476, true, 3), (478, true, 1), (541, true, 1), (557, true, 1), (559, true, 1), (574, true, 1), (1487, false, 14)]
    [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1261, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 3), (3, true, 1), (21, true, 2), (36, true, 2), (46, true, 2), (52, true, 1), (149, true, 1), (170, true, 2), (197, true, 1), (205, true, 1), (212, true, 1), (218, true, 1), (229, true, 1), (472, true, 2), (473, true, 3), (475, true, 3), (476, true, 2), (490, true, 1), (541, true, 1), (555, true, 1), (562, true, 1), (577, true, 1), (1487, true, 2), (1488, false, 1), (1489, false, 7)]
    [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1261, false, 1)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
