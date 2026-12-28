import ProofLab.Erdos1011S8EqN41l7r247j149t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R247J149T3 잎 2개 (파트 1). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t3Rows [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 23), (1, true, 5), (3, true, 7), (21, true, 6), (36, true, 9), (43, true, 8), (46, true, 13), (52, true, 22), (66, true, 9), (82, true, 2), (90, true, 9), (92, true, 1), (97, true, 10), (101, true, 2), (105, true, 9), (108, true, 10), (139, true, 3), (149, true, 11), (157, true, 8), (170, true, 4), (178, true, 1), (185, true, 1), (188, true, 2), (197, true, 4), (205, true, 11), (213, true, 7), (214, true, 7), (218, true, 14), (229, true, 11), (239, true, 1), (267, true, 1), (288, true, 3), (472, true, 1), (473, true, 23), (475, true, 23), (476, true, 9), (477, true, 8), (481, true, 1), (490, true, 11), (505, true, 3), (1487, false, 50), (1488, true, 11), (1489, true, 8)]
    [(102, false, 1), (132, false, 1), (164, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t3Rows [⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 29), (21, true, 10), (24, true, 12), (36, true, 12), (46, true, 11), (52, true, 29), (55, true, 11), (66, true, 18), (82, true, 12), (90, true, 18), (96, true, 7), (97, true, 17), (101, true, 12), (105, true, 18), (106, true, 6), (108, true, 30), (134, true, 5), (148, true, 12), (160, true, 12), (165, true, 5), (173, true, 5), (178, true, 4), (180, true, 7), (188, true, 7), (189, true, 3), (193, true, 1), (204, true, 12), (213, true, 12), (217, true, 12), (228, true, 12), (239, true, 6), (267, true, 6), (472, true, 12), (473, true, 24), (475, true, 12), (476, true, 17), (477, true, 12), (490, true, 12), (492, true, 5), (1487, true, 12), (1488, false, 72)]
    [(102, false, 6), (132, false, 6), (164, false, 6)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
