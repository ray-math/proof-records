import ProofLab.Erdos1011S8EqN41l7r247j149t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R247J149T2 잎 1개 (파트 12). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 45), (21, true, 48), (36, true, 84), (52, true, 48), (66, true, 36), (90, true, 36), (97, true, 36), (105, true, 36), (109, true, 36), (134, true, 14), (148, true, 18), (160, true, 36), (170, true, 30), (185, true, 21), (188, true, 22), (197, true, 6), (199, true, 15), (206, true, 12), (210, true, 6), (214, true, 3), (221, true, 3), (225, true, 6), (227, true, 18), (239, true, 6), (288, true, 18), (472, true, 45), (473, true, 61), (475, true, 30), (476, true, 66), (477, true, 36), (532, true, 5), (534, true, 14), (535, true, 3), (541, true, 9), (553, true, 7), (554, true, 8), (555, true, 7), (562, true, 8), (564, true, 1), (615, true, 8), (616, true, 9), (1487, true, 72), (1488, true, 75), (1489, true, 36), (1490, true, 48), (1491, true, 54)]
    [(1132, false, 9), (1133, false, 9), (1134, false, 9), (1164, false, 9), (1166, false, 9), (1196, false, 9), (1198, false, 9), (1260, false, 9), (1262, false, 9)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
